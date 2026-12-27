/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  x86-64 Machine Superoptimizer Rewrites — Tagged-Union Payload Pointers,
  Live Registers & EFLAGS Preservation (`Wave O24`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/X64SuperoptMachRewriteSound.lean
  Mirrors:
    - `x64_superopt_mach.zed` / `zed/backend/x64_full/superopt.zed`
        (`x64_encode_lea_sib`, `x64_lower_mul_const`, `x64_lower_add3`,
         `x64_lower_shift_add_lea`, `x64_lower_bmi_idiom`,
         `x64_superopt_is_flag_killer`, `x64_superopt_flags_dead_after`)
    - `zed/backend/x64_full/superopt_peephole_core.zed`
        (`zero_vreg`, `emit_lea_sib_vreg`, `emit_double_vreg`,
         `try_mul_superopt`; former helpers emit_bmi1, emit_bmi2 were removed/refactored)
    - `zed/backend/x64_full/x64_peephole.zed`
        (`flags_dead_after`, `scratch_dead_after`, post-emit rewrite safety)
    - `zed/backend/x64_full/ir_rep_types.zed`
        (`TagDomain`, `IrRep`, 2-word `#tagged(TagDomain, IrRep)` union pairs,
         Perceus RC heap-pointer payload discipline)

  Complete standalone (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Architectural x86-64 Machine State, 5-Flag EFLAGS, Tagged-Union
             Register Typing & Perceus RC Payload-Pointer Validity
    Part 2 — x86-64 Machine Instruction Set (`MachInst`), Operational Semantics,
             Frame Lemmas & Tagged-Union Payload-Pointer Preservation
    Part 3 — Exact 64-Bit Bitvector & EFLAGS Algebraic Identities
    Part 4 — Machine Superoptimizer Rewrite Rules (`MachRewriteRule`),
             Precondition Guards & Individual Rule Soundness Theorems
    Part 5 — Backward Live-Register & Live-EFLAGS Dataflow, Contextual Congruence,
             End-to-End Pass Driver & Tagged-Union Unwrap Safety
    Part 6 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
             Proving Strict Necessity of Every Guard & Side-Condition
    Part 7 — Kernel-Checked Executable Positive Witnesses (`decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/X64SuperoptMachRewriteSound.lean
-/

namespace ZedVerify.X64SuperoptMachRewriteSound

/-! ============================================================================
    Part 1: Architectural x86-64 Machine State, 5-Flag EFLAGS, Tagged-Union
            Register Typing & Perceus RC Payload-Pointer Validity
    ============================================================================ -/

/-- Architectural x86-64 general-purpose register index (`0..15`). -/
abbrev Reg := Fin 16

/-- 64-bit architectural machine word. -/
abbrev Word64 := BitVec 64

/-- 32-bit architectural machine word (for zero-extending 32-bit x86-64 ops). -/
abbrev Word32 := BitVec 32

/-- 8-bit architectural byte. -/
abbrev Byte := BitVec 8

/-- Canonical x86-64 GPR encodings matching `zed/backend/x64_full/inst.zed`. -/
def RAX : Reg := ⟨0, by decide⟩
def RCX : Reg := ⟨1, by decide⟩
def RDX : Reg := ⟨2, by decide⟩
def RBX : Reg := ⟨3, by decide⟩
def RSP : Reg := ⟨4, by decide⟩
def RBP : Reg := ⟨5, by decide⟩
def RSI : Reg := ⟨6, by decide⟩
def RDI : Reg := ⟨7, by decide⟩
def R8  : Reg := ⟨8, by decide⟩
def R9  : Reg := ⟨9, by decide⟩
def R10 : Reg := ⟨10, by decide⟩
def R11 : Reg := ⟨11, by decide⟩
def R12 : Reg := ⟨12, by decide⟩
def R13 : Reg := ⟨13, by decide⟩
def R14 : Reg := ⟨14, by decide⟩
def R15 : Reg := ⟨15, by decide⟩

/-- Register live-set mask over all 16 x86-64 GPRs. -/
abbrev RegMask := Reg → Bool

/-- Empty register mask (no register live). -/
def RegMask.empty : RegMask := fun _ => false

/-- Full register mask (every register live). -/
def RegMask.all : RegMask := fun _ => true

/-- Singleton register mask containing only `r`. -/
def RegMask.single (r : Reg) : RegMask := fun x => decide (x = r)

/-- Pointwise union of two register masks. -/
def RegMask.union (a b : RegMask) : RegMask := fun r => a r || b r

/-- Remove register `r` from mask `m`. -/
def RegMask.remove (m : RegMask) (r : Reg) : RegMask := fun x => if x = r then false else m x

/-- Add register `r` to mask `m`. -/
def RegMask.insert (m : RegMask) (r : Reg) : RegMask := fun x => if x = r then true else m x

/-- Register mask inclusion `a ⊆ b`. -/
def RegMask.Subset (a b : RegMask) : Prop := ∀ r, a r = true → b r = true

theorem RegMask.subset_refl (a : RegMask) : RegMask.Subset a a := fun _ h => h

theorem RegMask.subset_trans {a b c : RegMask}
    (hab : RegMask.Subset a b) (hbc : RegMask.Subset b c) : RegMask.Subset a c :=
  fun r hr => hbc r (hab r hr)

theorem RegMask.empty_subset (a : RegMask) : RegMask.Subset RegMask.empty a :=
  fun _ h => by simp [RegMask.empty] at h

theorem RegMask.subset_all (a : RegMask) : RegMask.Subset a RegMask.all :=
  fun _ _ => rfl

theorem RegMask.subset_union_left (a b : RegMask) : RegMask.Subset a (RegMask.union a b) := by
  intro r hr
  simp [RegMask.union, hr]

theorem RegMask.subset_union_right (a b : RegMask) : RegMask.Subset b (RegMask.union a b) := by
  intro r hr
  simp [RegMask.union, hr]

theorem RegMask.remove_subset (m : RegMask) (r : Reg) : RegMask.Subset (RegMask.remove m r) m := by
  intro x hx
  simp only [RegMask.remove] at hx
  split at hx
  · contradiction
  · exact hx

theorem RegMask.subset_insert (m : RegMask) (r : Reg) : RegMask.Subset m (RegMask.insert m r) := by
  intro x hx
  simp only [RegMask.insert]
  split
  · rfl
  · exact hx

/-- The 5 architectural arithmetic/status flags in x86-64 `EFLAGS`/`RFLAGS`. -/
structure EFlags where
  zf : Bool  -- Zero Flag (bit 6)
  sf : Bool  -- Sign Flag (bit 7)
  pf : Bool  -- Parity Flag (bit 2): even parity of least-significant byte
  cf : Bool  -- Carry Flag (bit 0)
  of : Bool  -- Overflow Flag (bit 11)
  deriving DecidableEq, Repr

/-- Default zeroed `EFlags`. -/
def EFlags.zero : EFlags := ⟨false, false, false, false, false⟩

/-- Extract the least-significant byte of a 64-bit word. -/
def lowByte64 (x : Word64) : Byte := x.truncate 8

/-- Extract the least-significant byte of a 32-bit word. -/
def lowByte32 (x : Word32) : Byte := x.truncate 8

/-- Intel SDM Vol. 1 §3.4.3.1 even parity of the low 8 bits (`PF = 1` iff popcount is even). -/
def parity8 (b : Byte) : Bool :=
  let b0 := b.getLsbD 0
  let b1 := b.getLsbD 1
  let b2 := b.getLsbD 2
  let b3 := b.getLsbD 3
  let b4 := b.getLsbD 4
  let b5 := b.getLsbD 5
  let b6 := b.getLsbD 6
  let b7 := b.getLsbD 7
  !(xor (xor (xor b0 b1) (xor b2 b3)) (xor (xor b4 b5) (xor b6 b7)))

/-- Sign bit (bit 63) of a 64-bit word. -/
def msb64 (x : Word64) : Bool := x.getLsbD 63

/-- Sign bit (bit 31) of a 32-bit word. -/
def msb32 (x : Word32) : Bool := x.getLsbD 31

/-- Exact `EFLAGS` produced by 64-bit `add a, b`. -/
def addFlags64 (a b : Word64) : EFlags :=
  let r := a + b
  let cf := decide (a.toNat + b.toNat ≥ 2 ^ 64)
  let of := (msb64 a == msb64 b) && (msb64 r != msb64 a)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := cf
    of := of }

/-- Exact `EFLAGS` produced by 64-bit `sub a, b` and `cmp a, b`. -/
def subFlags64 (a b : Word64) : EFlags :=
  let r := a - b
  let cf := decide (a.toNat < b.toNat)
  let of := (msb64 a != msb64 b) && (msb64 r != msb64 a)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := cf
    of := of }

/-- Exact `EFLAGS` produced by 64-bit `inc` (preserves `CF`!). -/
def incFlags64 (oldCf : Bool) (a : Word64) : EFlags :=
  let f := addFlags64 a 1#64
  { f with cf := oldCf }

/-- Exact `EFLAGS` produced by 64-bit `dec` (preserves `CF`!). -/
def decFlags64 (oldCf : Bool) (a : Word64) : EFlags :=
  let f := subFlags64 a 1#64
  { f with cf := oldCf }

/-- Exact `EFLAGS` produced by 64-bit `neg a` (`0 - a`). -/
def negFlags64 (a : Word64) : EFlags := subFlags64 0#64 a

/-- Exact `EFLAGS` produced by 64-bit logical instructions (`and`, `or`, `xor`, `test`).
    `CF` and `OF` are unconditionally cleared. -/
def logicFlags64 (r : Word64) : EFlags :=
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := false
    of := false }

/-- Exact `EFLAGS` produced by 32-bit logical instructions (`and32`, `xor32`).
    `SF` reflects bit 31 (NOT bit 63!), and `CF`/`OF` are cleared. -/
def logicFlags32 (r : Word32) : EFlags :=
  { zf := decide (r == 0#32)
    sf := msb32 r
    pf := parity8 (lowByte32 r)
    cf := false
    of := false }

/-- Exact `EFLAGS` produced by 64-bit `shl x, k` (with count masked to 6 bits; count 0 preserves flags). -/
def shlFlags64 (old : EFlags) (x : Word64) (k : Nat) : EFlags :=
  let cnt := k % 64
  if cnt = 0 then old
  else
    let r := x <<< cnt
    let cf := x.getLsbD (64 - cnt)
    let of := if cnt = 1 then xor (msb64 r) cf else old.of
    { zf := decide (r == 0#64)
      sf := msb64 r
      pf := parity8 (lowByte64 r)
      cf := cf
      of := of }

/-- Exact `EFLAGS` produced by 64-bit logical `shr x, k`. -/
def shrFlags64 (old : EFlags) (x : Word64) (k : Nat) : EFlags :=
  let cnt := k % 64
  if cnt = 0 then old
  else
    let r := x >>> cnt
    let cf := x.getLsbD (cnt - 1)
    let of := if cnt = 1 then msb64 x else old.of
    { zf := decide (r == 0#64)
      sf := msb64 r
      pf := parity8 (lowByte64 r)
      cf := cf
      of := of }

/-- Exact `EFLAGS` produced by 64-bit arithmetic `sar x, k`. -/
def sarFlags64 (old : EFlags) (x : Word64) (k : Nat) : EFlags :=
  let cnt := k % 64
  if cnt = 0 then old
  else
    let r := BitVec.sshiftRight x cnt
    let cf := x.getLsbD (cnt - 1)
    let of := if cnt = 1 then false else old.of
    { zf := decide (r == 0#64)
      sf := msb64 r
      pf := parity8 (lowByte64 r)
      cf := cf
      of := of }

/-- Exact `EFLAGS` produced by 64-bit `ror x, k` (`CF` becomes new MSB; `ZF/SF/PF` unchanged). -/
def rorFlags64 (old : EFlags) (x : Word64) (k : Nat) : EFlags :=
  let cnt := k % 64
  if cnt = 0 then old
  else
    let r := BitVec.rotateRight x cnt
    let cf := msb64 r
    let of := if cnt = 1 then xor (msb64 r) (r.getLsbD 62) else old.of
    { old with cf := cf, of := of }

/-- Exact `EFLAGS` produced by 64-bit signed `imul a, b`. -/
def imulFlags64 (a b : Word64) : EFlags :=
  let prod : Int := a.toInt * b.toInt
  let r : Word64 := a * b
  let ovf := decide (prod ≠ r.toInt)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := ovf
    of := ovf }

/-- Exact `EFLAGS` produced by BMI1 `andn`, `blsi`, `blsr`, `blsmsk` (`CF` for `blsi`/`blsr`/`blsmsk`,
    `OF` cleared, `ZF`/`SF` set from result). -/
def bmi1Flags64 (r : Word64) (cfVal : Bool) : EFlags :=
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := cfVal
    of := false }

/-- Exact `EFLAGS` produced by BMI2 `bzhi a, b`. -/
def bzhiFlags64 (a b : Word64) : EFlags :=
  let idx := (b.truncate 8).toNat
  let r := if idx ≥ 64 then a else a &&& ((1#64 <<< idx) - 1#64)
  { zf := decide (r == 0#64)
    sf := msb64 r
    pf := parity8 (lowByte64 r)
    cf := decide (idx ≥ 64)
    of := false }

/-- Per-flag liveness mask over the 5 architectural `EFLAGS`. -/
structure FlagMask where
  zf : Bool
  sf : Bool
  pf : Bool
  cf : Bool
  of : Bool
  deriving DecidableEq, Repr

/-- No flags live. -/
def FlagMask.none : FlagMask := ⟨false, false, false, false, false⟩

/-- All 5 flags live. -/
def FlagMask.all : FlagMask := ⟨true, true, true, true, true⟩

/-- Only `ZF` live (common for tagged-union `#singleNonAtom` `tag == 0` checks). -/
def FlagMask.zfOnly : FlagMask := ⟨true, false, false, false, false⟩

/-- All flags except `SF` live (relevant for 32-bit zero-extending `and32` narrowing). -/
def FlagMask.noSf : FlagMask := ⟨true, false, true, true, true⟩

/-- Pointwise union of two `FlagMask`s. -/
def FlagMask.union (a b : FlagMask) : FlagMask :=
  ⟨a.zf || b.zf, a.sf || b.sf, a.pf || b.pf, a.cf || b.cf, a.of || b.of⟩

/-- Pointwise difference `a \ b` (flags live in `a` and not killed by `b`). -/
def FlagMask.diff (a b : FlagMask) : FlagMask :=
  ⟨a.zf && !b.zf, a.sf && !b.sf, a.pf && !b.pf, a.cf && !b.cf, a.of && !b.of⟩

/-- Partial order on `FlagMask` (`a ≤ b`). -/
def FlagMask.Le (a b : FlagMask) : Prop :=
  (a.zf = true → b.zf = true) ∧
  (a.sf = true → b.sf = true) ∧
  (a.pf = true → b.pf = true) ∧
  (a.cf = true → b.cf = true) ∧
  (a.of = true → b.of = true)

theorem FlagMask.le_refl (a : FlagMask) : FlagMask.Le a a :=
  ⟨id, id, id, id, id⟩

theorem FlagMask.le_trans {a b c : FlagMask}
    (hab : FlagMask.Le a b) (hbc : FlagMask.Le b c) : FlagMask.Le a c :=
  ⟨fun h => hbc.1 (hab.1 h), fun h => hbc.2.1 (hab.2.1 h),
   fun h => hbc.2.2.1 (hab.2.2.1 h), fun h => hbc.2.2.2.1 (hab.2.2.2.1 h),
   fun h => hbc.2.2.2.2 (hab.2.2.2.2 h)⟩

theorem FlagMask.none_le (a : FlagMask) : FlagMask.Le FlagMask.none a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [FlagMask.none] at h

theorem FlagMask.le_all (a : FlagMask) : FlagMask.Le a FlagMask.all :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- Two `EFlags` values agree on all flags marked live in `m`. -/
def FlagsEqOn (m : FlagMask) (f1 f2 : EFlags) : Prop :=
  (m.zf = true → f1.zf = f2.zf) ∧
  (m.sf = true → f1.sf = f2.sf) ∧
  (m.pf = true → f1.pf = f2.pf) ∧
  (m.cf = true → f1.cf = f2.cf) ∧
  (m.of = true → f1.of = f2.of)

theorem FlagsEqOn.refl (m : FlagMask) (f : EFlags) : FlagsEqOn m f f :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem FlagsEqOn.symm {m : FlagMask} {f1 f2 : EFlags} (h : FlagsEqOn m f1 f2) :
    FlagsEqOn m f2 f1 :=
  ⟨fun hz => (h.1 hz).symm, fun hs => (h.2.1 hs).symm,
   fun hp => (h.2.2.1 hp).symm, fun hc => (h.2.2.2.1 hc).symm,
   fun ho => (h.2.2.2.2 ho).symm⟩

theorem FlagsEqOn.trans {m : FlagMask} {f1 f2 f3 : EFlags}
    (h12 : FlagsEqOn m f1 f2) (h23 : FlagsEqOn m f2 f3) : FlagsEqOn m f1 f3 :=
  ⟨fun hz => (h12.1 hz).trans (h23.1 hz),
   fun hs => (h12.2.1 hs).trans (h23.2.1 hs),
   fun hp => (h12.2.2.1 hp).trans (h23.2.2.1 hp),
   fun hc => (h12.2.2.2.1 hc).trans (h23.2.2.2.1 hc),
   fun ho => (h12.2.2.2.2 ho).trans (h23.2.2.2.2 ho)⟩

theorem FlagsEqOn.of_eq (m : FlagMask) {f1 f2 : EFlags} (h : f1 = f2) : FlagsEqOn m f1 f2 := by
  subst h
  exact FlagsEqOn.refl m f1

theorem FlagsEqOn.none (f1 f2 : EFlags) : FlagsEqOn FlagMask.none f1 f2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [FlagMask.none] at h

theorem FlagsEqOn.mono {m1 m2 : FlagMask} {f1 f2 : EFlags}
    (hle : FlagMask.Le m1 m2) (h : FlagsEqOn m2 f1 f2) : FlagsEqOn m1 f1 f2 :=
  ⟨fun hz => h.1 (hle.1 hz), fun hs => h.2.1 (hle.2.1 hs),
   fun hp => h.2.2.1 (hle.2.2.1 hp), fun hc => h.2.2.2.1 (hle.2.2.2.1 hc),
   fun ho => h.2.2.2.2 (hle.2.2.2.2 ho)⟩

/-- All 16 architectural x86-64 condition codes (`CC` in `inst.zed`). -/
inductive CondCode where
  | e  | ne | l  | ge | le | g  | b  | ae
  | be | a  | s  | ns | o  | no | p  | np
  deriving DecidableEq, Repr

/-- Evaluate x86-64 condition code `cc` against `EFlags`. -/
def evalCC (cc : CondCode) (f : EFlags) : Bool :=
  match cc with
  | .e  => f.zf
  | .ne => !f.zf
  | .l  => xor f.sf f.of
  | .ge => !(xor f.sf f.of)
  | .le => f.zf || xor f.sf f.of
  | .g  => !f.zf && !(xor f.sf f.of)
  | .b  => f.cf
  | .ae => !f.cf
  | .be => f.cf || f.zf
  | .a  => !f.cf && !f.zf
  | .s  => f.sf
  | .ns => !f.sf
  | .o  => f.of
  | .no => !f.of
  | .p  => f.pf
  | .np => !f.pf

/-- Exact `FlagMask` read by condition code `cc`. -/
def ccFlagMask (cc : CondCode) : FlagMask :=
  match cc with
  | .e  | .ne => ⟨true, false, false, false, false⟩
  | .l  | .ge => ⟨false, true, false, false, true⟩
  | .le | .g  => ⟨true, true, false, false, true⟩
  | .b  | .ae => ⟨false, false, false, true, false⟩
  | .be | .a  => ⟨true, false, false, true, false⟩
  | .s  | .ns => ⟨false, true, false, false, false⟩
  | .o  | .no => ⟨false, false, false, false, true⟩
  | .p  | .np => ⟨false, false, true, false, false⟩

/-- Evaluating any condition code depends only on the flags in `ccFlagMask cc`. -/
theorem evalCC_eq_of_flagsEqOn (cc : CondCode) {f1 f2 : EFlags}
    (h : FlagsEqOn (ccFlagMask cc) f1 f2) : evalCC cc f1 = evalCC cc f2 := by
  cases cc <;> simp [ccFlagMask, FlagsEqOn, evalCC] at h ⊢ <;> simp_all

/-! ### Tagged-Union Representation, Payload Pointers & Perceus RC Heap -/

/-- Discriminator tag-domain discipline matching `ir_rep_types.zed` `TagDomain`.
    - `singleNonAtom`: `tag == 0` selects the non-atom payload; nonzero tags are bare atoms.
    - `multiNonAtom payloadTag`: `tag == payloadTag` selects the heap payload pointer.
    - `atomOnly`: pure atom union with no heap payload pointer. -/
inductive TagDomain where
  | singleNonAtom
  | multiNonAtom (payloadTag : Word64)
  | atomOnly
  deriving DecidableEq, Repr

/-- Returns `true` iff discriminator `tagVal` selects a heap-allocated payload pointer. -/
def tagSelectsPtr (dom : TagDomain) (tagVal : Word64) : Bool :=
  match dom with
  | .singleNonAtom        => tagVal == 0#64
  | .multiNonAtom payTag  => tagVal == payTag
  | .atomOnly             => false

/-- Payload representation kind carried in the second word of a 2-word tagged union. -/
inductive PayloadKind where
  | scalarI64
  | rcHeapPtr (rcKind : Nat)
  | structBox (fields : Nat)
  deriving DecidableEq, Repr

/-- Architectural register value class at a machine program point.
    Separates unboxed scalars from direct RC pointers, 2-word tagged-union
    `(tagReg, payloadReg)` pairs, and stack/frame pointers (`RSP`, `RBP`). -/
inductive RegClass where
  | scalar
  | rcPtr (rcKind : Nat)
  | unionTag (dom : TagDomain) (payloadReg : Reg)
  | unionPayload (dom : TagDomain) (tagReg : Reg) (kind : PayloadKind)
  | framePtr
  deriving DecidableEq, Repr

/-- Register-file representation typing map. -/
abbrev RegTyping := Reg → RegClass

/-- Returns `true` iff register `r` is classified as a pure unboxed scalar. -/
def regIsScalar (ty : RegTyping) (r : Reg) : Bool :=
  match ty r with
  | .scalar => true
  | _       => false

/-- Returns `true` iff register `r` holds either half of a 2-word tagged union. -/
def regIsTaggedUnion (ty : RegTyping) (r : Reg) : Bool :=
  match ty r with
  | .unionTag _ _      => true
  | .unionPayload _ _ _ => true
  | _                  => false

/-- Returns `true` iff register `r` may carry a live 64-bit heap or frame pointer
    (whose upper 32 bits and provenance must never be truncated or forged). -/
def regIsPtrBearing (ty : RegTyping) (r : Reg) : Bool :=
  match ty r with
  | .rcPtr _                       => true
  | .unionPayload _ _ (.rcHeapPtr _) => true
  | .unionPayload _ _ (.structBox _) => true
  | .framePtr                      => true
  | _                              => false

/-- Perceus reference-counted heap object pointed to by an `rcPtr` or tagged-union payload. -/
structure HeapObj where
  refcount    : Nat
  live        : Bool
  kind        : Nat
  payloadData : Word64
  deriving DecidableEq, Repr

/-- Abstract Perceus RC heap mapping 64-bit addresses to optional heap objects. -/
abbrev Heap := Word64 → Option HeapObj

/-- Tagged-union payload-pointer validity invariant for register file `regs` and heap `heap`.
    Every direct `rcPtr` and every `unionPayload` whose paired `unionTag` selects a heap
    pointer must hold a non-null 64-bit address resolving to a live Perceus object with
    `refcount ≥ 1` and matching `kind`. -/
def TaggedUnionPtrValid (ty : RegTyping) (regs : Reg → Word64) (heap : Heap) : Prop :=
  (∀ r k, ty r = .rcPtr k →
    regs r ≠ 0#64 ∧
    ∃ obj, heap (regs r) = some obj ∧ obj.live = true ∧ obj.refcount ≥ 1 ∧ obj.kind = k) ∧
  (∀ rPay dom rTag k, ty rPay = .unionPayload dom rTag (.rcHeapPtr k) →
    rTag ≠ rPay ∧
    ty rTag = .unionTag dom rPay ∧
    (tagSelectsPtr dom (regs rTag) = true →
      regs rPay ≠ 0#64 ∧
      ∃ obj, heap (regs rPay) = some obj ∧ obj.live = true ∧ obj.refcount ≥ 1 ∧ obj.kind = k)) ∧
  (∀ rPay dom rTag fields, ty rPay = .unionPayload dom rTag (.structBox fields) →
    rTag ≠ rPay ∧
    ty rTag = .unionTag dom rPay ∧
    (tagSelectsPtr dom (regs rTag) = true →
      regs rPay ≠ 0#64 ∧
      ∃ obj, heap (regs rPay) = some obj ∧ obj.live = true ∧ obj.refcount ≥ 1))

/-- Full x86-64 machine state for machine-level superoptimizer verification. -/
structure MachState where
  regs   : Reg → Word64
  eflags : EFlags
  mem    : Word64 → Word64
  heap   : Heap
  fault  : Bool

/-- Functional register update `s[r := v]`. -/
def MachState.setReg (s : MachState) (r : Reg) (v : Word64) : MachState :=
  { s with regs := fun x => if x = r then v else s.regs x }

/-- Functional register + EFLAGS update. -/
def MachState.setRegFlags (s : MachState) (r : Reg) (v : Word64) (f : EFlags) : MachState :=
  { s with regs := fun x => if x = r then v else s.regs x, eflags := f }

/-- Functional EFLAGS-only update. -/
def MachState.setFlags (s : MachState) (f : EFlags) : MachState :=
  { s with eflags := f }

/-- Functional memory update. -/
def MachState.setMem (s : MachState) (addr v : Word64) : MachState :=
  { s with mem := fun a => if a = addr then v else s.mem a }

theorem setReg_same (s : MachState) (r : Reg) (v : Word64) :
    (s.setReg r v).regs r = v := by
  simp [MachState.setReg]

theorem setReg_other (s : MachState) {r x : Reg} (h : x ≠ r) (v : Word64) :
    (s.setReg r v).regs x = s.regs x := by
  simp [MachState.setReg, h]

theorem setRegFlags_same (s : MachState) (r : Reg) (v : Word64) (f : EFlags) :
    (s.setRegFlags r v f).regs r = v := by
  simp [MachState.setRegFlags]

theorem setRegFlags_other (s : MachState) {r x : Reg} (h : x ≠ r) (v : Word64) (f : EFlags) :
    (s.setRegFlags r v f).regs x = s.regs x := by
  simp [MachState.setRegFlags, h]

/-- Updating any scalar register preserves `TaggedUnionPtrValid`. -/
theorem setReg_scalar_preserves_taggedUnionPtrValid
    {ty : RegTyping} {s : MachState} {r : Reg} (hSc : regIsScalar ty r = true)
    (v : Word64) (hValid : TaggedUnionPtrValid ty s.regs s.heap) :
    TaggedUnionPtrValid ty (s.setReg r v).regs s.heap := by
  have hne : ∀ x, ty x ≠ .scalar → x ≠ r := by
    intro x hx hEq
    subst hEq
    unfold regIsScalar at hSc
    cases hty : ty x <;> rw [hty] at hSc hx <;> simp at hSc hx
  rcases hValid with ⟨hRc, hPayRc, hPayBox⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x k htx
    have hxr : x ≠ r := hne x (by rw [htx]; intro h; cases h)
    rw [setReg_other s hxr v]
    exact hRc x k htx
  · intro rPay dom rTag k htPay
    rcases hPayRc rPay dom rTag k htPay with ⟨hDisj, htTag, hPtr⟩
    have hPayNe : rPay ≠ r := hne rPay (by rw [htPay]; intro h; cases h)
    have hTagNe : rTag ≠ r := hne rTag (by rw [htTag]; intro h; cases h)
    refine ⟨hDisj, htTag, ?_⟩
    rw [setReg_other s hTagNe v, setReg_other s hPayNe v]
    exact hPtr
  · intro rPay dom rTag fields htPay
    rcases hPayBox rPay dom rTag fields htPay with ⟨hDisj, htTag, hPtr⟩
    have hPayNe : rPay ≠ r := hne rPay (by rw [htPay]; intro h; cases h)
    have hTagNe : rTag ≠ r := hne rTag (by rw [htTag]; intro h; cases h)
    refine ⟨hDisj, htTag, ?_⟩
    rw [setReg_other s hTagNe v, setReg_other s hPayNe v]
    exact hPtr

/-- Updating any scalar register with new EFLAGS preserves `TaggedUnionPtrValid`. -/
theorem setRegFlags_scalar_preserves_taggedUnionPtrValid
    {ty : RegTyping} {s : MachState} {r : Reg} (hSc : regIsScalar ty r = true)
    (v : Word64) (f : EFlags) (hValid : TaggedUnionPtrValid ty s.regs s.heap) :
    TaggedUnionPtrValid ty (s.setRegFlags r v f).regs s.heap :=
  setReg_scalar_preserves_taggedUnionPtrValid hSc v hValid

/-- Register mask requiring all non-scalar (tagged-union, RC pointer, frame pointer) registers
    to be treated as protected/preserved. -/
def nonScalarMask (ty : RegTyping) : RegMask := fun r => !regIsScalar ty r

/-- Live-view observational equivalence between two x86-64 machine states.
    Requires agreement on:
      1. fault status,
      2. every live GPR in `liveRegs`,
      3. every live flag in `liveFlags`,
      4. linear memory `mem` and Perceus RC `heap`,
      5. every non-scalar (tagged-union tag/payload, direct RC pointer, frame pointer) register,
      6. `TaggedUnionPtrValid ty` invariant preservation. -/
def MachObsEq (liveRegs : RegMask) (liveFlags : FlagMask) (ty : RegTyping)
    (s1 s2 : MachState) : Prop :=
  s1.fault = s2.fault ∧
  (s1.fault = false →
    (∀ r, liveRegs r = true → s1.regs r = s2.regs r) ∧
    FlagsEqOn liveFlags s1.eflags s2.eflags ∧
    s1.mem = s2.mem ∧
    s1.heap = s2.heap ∧
    (∀ r, regIsScalar ty r = false → s1.regs r = s2.regs r))

theorem MachObsEq.refl (lr : RegMask) (lf : FlagMask) (ty : RegTyping) (s : MachState) :
    MachObsEq lr lf ty s s :=
  ⟨rfl, fun _ => ⟨fun _ _ => rfl, FlagsEqOn.refl lf s.eflags, rfl, rfl, fun _ _ => rfl⟩⟩

theorem MachObsEq.symm {lr : RegMask} {lf : FlagMask} {ty : RegTyping} {s1 s2 : MachState}
    (h : MachObsEq lr lf ty s1 s2) : MachObsEq lr lf ty s2 s1 :=
  ⟨h.1.symm, fun hf2 =>
    let hf1 := h.1.trans hf2
    let h' := h.2 hf1
    ⟨fun r hr => (h'.1 r hr).symm, h'.2.1.symm, h'.2.2.1.symm,
     h'.2.2.2.1.symm, fun r hr => (h'.2.2.2.2 r hr).symm⟩⟩

theorem MachObsEq.trans {lr : RegMask} {lf : FlagMask} {ty : RegTyping} {s1 s2 s3 : MachState}
    (h12 : MachObsEq lr lf ty s1 s2) (h23 : MachObsEq lr lf ty s2 s3) :
    MachObsEq lr lf ty s1 s3 :=
  ⟨h12.1.trans h23.1, fun hf1 =>
    let hf2 := h12.1.symm.trans hf1
    let a := h12.2 hf1
    let b := h23.2 hf2
    ⟨fun r hr => (a.1 r hr).trans (b.1 r hr),
     a.2.1.trans b.2.1,
     a.2.2.1.trans b.2.2.1,
     a.2.2.2.1.trans b.2.2.2.1,
     fun r hr => (a.2.2.2.2 r hr).trans (b.2.2.2.2 r hr)⟩⟩

theorem MachObsEq.mono {lr1 lr2 : RegMask} {lf1 lf2 : FlagMask} {ty : RegTyping}
    {s1 s2 : MachState}
    (hr : RegMask.Subset lr1 lr2) (hf : FlagMask.Le lf1 lf2)
    (h : MachObsEq lr2 lf2 ty s1 s2) : MachObsEq lr1 lf1 ty s1 s2 :=
  ⟨h.1, fun hf1 =>
    let h' := h.2 hf1
    ⟨fun r hlr => h'.1 r (hr r hlr), h'.2.1.mono hf, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2⟩⟩

/-- `MachObsEq` transfers `TaggedUnionPtrValid` bi-directionally on non-faulting states because
    all non-scalar registers and the Perceus heap agree identically. -/
theorem MachObsEq.preserves_taggedUnionPtrValid {lr : RegMask} {lf : FlagMask} {ty : RegTyping}
    {s1 s2 : MachState} (hEq : MachObsEq lr lf ty s1 s2) (hNoFault : s1.fault = false)
    (hValid : TaggedUnionPtrValid ty s1.regs s1.heap) :
    TaggedUnionPtrValid ty s2.regs s2.heap := by
  have hBody := hEq.2 hNoFault
  have hNonSc : ∀ r, ty r ≠ .scalar → s1.regs r = s2.regs r := by
    intro r hr
    apply hBody.2.2.2.2 r
    unfold regIsScalar
    cases hty : ty r <;> rw [hty] at hr <;> simp at hr ⊢
  have hHeap : s1.heap = s2.heap := hBody.2.2.2.1
  rcases hValid with ⟨hRc, hPayRc, hPayBox⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r k htr
    rw [← hHeap, ← hNonSc r (by rw [htr]; intro h; cases h)]
    exact hRc r k htr
  · intro rPay dom rTag k htPay
    rcases hPayRc rPay dom rTag k htPay with ⟨hDisj, htTag, hPtr⟩
    refine ⟨hDisj, htTag, ?_⟩
    rw [← hHeap, ← hNonSc rPay (by rw [htPay]; intro h; cases h),
        ← hNonSc rTag (by rw [htTag]; intro h; cases h)]
    exact hPtr
  · intro rPay dom rTag fields htPay
    rcases hPayBox rPay dom rTag fields htPay with ⟨hDisj, htTag, hPtr⟩
    refine ⟨hDisj, htTag, ?_⟩
    rw [← hHeap, ← hNonSc rPay (by rw [htPay]; intro h; cases h),
        ← hNonSc rTag (by rw [htTag]; intro h; cases h)]
    exact hPtr

/-! ============================================================================
    Part 2: x86-64 Machine Instruction Set (`MachInst`) & Operational Semantics
    ============================================================================ -/

/-- Canonical x86-64 machine instruction subset modeled for `x64_superopt_mach.zed`. -/
inductive MachInst where
  | movRR       (dst src : Reg)
  | movRI64     (dst : Reg) (imm : Word64)
  | movRI32Z    (dst : Reg) (imm : Word32)
  | xor32Self   (dst : Reg)
  | movZX8      (dst src : Reg)
  | addRR       (dst src : Reg)
  | addRI       (dst : Reg) (imm : Word64)
  | subRR       (dst src : Reg)
  | subRI       (dst : Reg) (imm : Word64)
  | incR        (dst : Reg)
  | decR        (dst : Reg)
  | negR        (dst : Reg)
  | imulRI      (dst src : Reg) (imm : Word64)
  | imulRR      (dst src : Reg)
  | andRR       (dst src : Reg)
  | andRI       (dst : Reg) (imm : Word64)
  | and32RI     (dst : Reg) (imm : Word32)
  | orRR        (dst src : Reg)
  | orRI        (dst : Reg) (imm : Word64)
  | xorRR       (dst src : Reg)
  | xorRI       (dst : Reg) (imm : Word64)
  | shlRI       (dst : Reg) (imm : Nat)
  | shrRI       (dst : Reg) (imm : Nat)
  | sarRI       (dst : Reg) (imm : Nat)
  | rorRI       (dst : Reg) (imm : Nat)
  | leaSib      (dst base idx : Reg) (scale : Fin 4) (disp : Word64)
  | leaBaseDisp (dst base : Reg) (disp : Word64)
  | andnRR      (dst a b : Reg)
  | blsiR       (dst src : Reg)
  | blsrR       (dst src : Reg)
  | blsmskR     (dst src : Reg)
  | bzhiRR      (dst a b : Reg)
  | rorxRI      (dst src : Reg) (imm : Nat)
  | cmpRR       (a b : Reg)
  | cmpRI       (a : Reg) (imm : Word64)
  | testRR      (a b : Reg)
  | cmovCC      (cc : CondCode) (dst src : Reg)
  | setCC       (cc : CondCode) (dst : Reg)
  | loadPayload (dst ptrReg : Reg)
  | loadMem     (dst base : Reg) (disp : Word64)
  | storeMem    (base : Reg) (disp : Word64) (src : Reg)
  | nop
  deriving DecidableEq, Repr

/-- Exact single-instruction operational semantics of `MachInst`.
    Once `s.fault = true`, subsequent instructions are sticky no-ops. -/
def execInst (s : MachState) (ins : MachInst) : MachState :=
  if s.fault then s
  else
    match ins with
    | .movRR dst src =>
        s.setReg dst (s.regs src)
    | .movRI64 dst imm =>
        s.setReg dst imm
    | .movRI32Z dst imm =>
        s.setReg dst (imm.zeroExtend 64)
    | .xor32Self dst =>
        s.setRegFlags dst 0#64 (logicFlags32 0#32)
    | .movZX8 dst src =>
        s.setReg dst ((s.regs src).truncate 8 |>.zeroExtend 64)
    | .addRR dst src =>
        let a := s.regs dst
        let b := s.regs src
        s.setRegFlags dst (a + b) (addFlags64 a b)
    | .addRI dst imm =>
        let a := s.regs dst
        s.setRegFlags dst (a + imm) (addFlags64 a imm)
    | .subRR dst src =>
        let a := s.regs dst
        let b := s.regs src
        s.setRegFlags dst (a - b) (subFlags64 a b)
    | .subRI dst imm =>
        let a := s.regs dst
        s.setRegFlags dst (a - imm) (subFlags64 a imm)
    | .incR dst =>
        let a := s.regs dst
        s.setRegFlags dst (a + 1#64) (incFlags64 s.eflags.cf a)
    | .decR dst =>
        let a := s.regs dst
        s.setRegFlags dst (a - 1#64) (decFlags64 s.eflags.cf a)
    | .negR dst =>
        let a := s.regs dst
        s.setRegFlags dst (-a) (negFlags64 a)
    | .imulRI dst src imm =>
        let a := s.regs src
        s.setRegFlags dst (a * imm) (imulFlags64 a imm)
    | .imulRR dst src =>
        let a := s.regs dst
        let b := s.regs src
        s.setRegFlags dst (a * b) (imulFlags64 a b)
    | .andRR dst src =>
        let r := s.regs dst &&& s.regs src
        s.setRegFlags dst r (logicFlags64 r)
    | .andRI dst imm =>
        let r := s.regs dst &&& imm
        s.setRegFlags dst r (logicFlags64 r)
    | .and32RI dst imm =>
        let r32 := (s.regs dst).truncate 32 &&& imm
        s.setRegFlags dst (r32.zeroExtend 64) (logicFlags32 r32)
    | .orRR dst src =>
        let r := s.regs dst ||| s.regs src
        s.setRegFlags dst r (logicFlags64 r)
    | .orRI dst imm =>
        let r := s.regs dst ||| imm
        s.setRegFlags dst r (logicFlags64 r)
    | .xorRR dst src =>
        let r := s.regs dst ^^^ s.regs src
        s.setRegFlags dst r (logicFlags64 r)
    | .xorRI dst imm =>
        let r := s.regs dst ^^^ imm
        s.setRegFlags dst r (logicFlags64 r)
    | .shlRI dst imm =>
        let a := s.regs dst
        let cnt := imm % 64
        s.setRegFlags dst (a <<< cnt) (shlFlags64 s.eflags a imm)
    | .shrRI dst imm =>
        let a := s.regs dst
        let cnt := imm % 64
        s.setRegFlags dst (a >>> cnt) (shrFlags64 s.eflags a imm)
    | .sarRI dst imm =>
        let a := s.regs dst
        let cnt := imm % 64
        s.setRegFlags dst (BitVec.sshiftRight a cnt) (sarFlags64 s.eflags a imm)
    | .rorRI dst imm =>
        let a := s.regs dst
        let cnt := imm % 64
        s.setRegFlags dst (BitVec.rotateRight a cnt) (rorFlags64 s.eflags a imm)
    | .leaSib dst base idx scale disp =>
        let addr := s.regs base + s.regs idx * (1#64 <<< scale.val) + disp
        s.setReg dst addr
    | .leaBaseDisp dst base disp =>
        s.setReg dst (s.regs base + disp)
    | .andnRR dst a b =>
        let r := (~~~(s.regs a)) &&& s.regs b
        s.setRegFlags dst r (bmi1Flags64 r false)
    | .blsiR dst src =>
        let x := s.regs src
        let r := (-x) &&& x
        s.setRegFlags dst r (bmi1Flags64 r (x != 0#64))
    | .blsrR dst src =>
        let x := s.regs src
        let r := (x - 1#64) &&& x
        s.setRegFlags dst r (bmi1Flags64 r (x == 0#64))
    | .blsmskR dst src =>
        let x := s.regs src
        let r := (x - 1#64) ^^^ x
        s.setRegFlags dst r (bmi1Flags64 r (x == 0#64))
    | .bzhiRR dst a b =>
        let x := s.regs a
        let idx := ((s.regs b).truncate 8).toNat
        let r := if idx ≥ 64 then x else x &&& ((1#64 <<< idx) - 1#64)
        s.setRegFlags dst r (bzhiFlags64 x (s.regs b))
    | .rorxRI dst src imm =>
        let x := s.regs src
        let cnt := imm % 64
        s.setReg dst (BitVec.rotateRight x cnt)
    | .cmpRR a b =>
        s.setFlags (subFlags64 (s.regs a) (s.regs b))
    | .cmpRI a imm =>
        s.setFlags (subFlags64 (s.regs a) imm)
    | .testRR a b =>
        s.setFlags (logicFlags64 (s.regs a &&& s.regs b))
    | .cmovCC cc dst src =>
        if evalCC cc s.eflags then s.setReg dst (s.regs src) else s
    | .setCC cc dst =>
        let b : Word64 := if evalCC cc s.eflags then 1#64 else 0#64
        s.setReg dst ((s.regs dst &&& (~~~0xFF#64)) ||| b)
    | .loadPayload dst ptrReg =>
        let ptr := s.regs ptrReg
        match s.heap ptr with
        | some obj =>
            if obj.live && obj.refcount ≥ 1 then s.setReg dst obj.payloadData
            else { s with fault := true }
        | none => { s with fault := true }
    | .loadMem dst base disp =>
        s.setReg dst (s.mem (s.regs base + disp))
    | .storeMem base disp src =>
        s.setMem (s.regs base + disp) (s.regs src)
    | .nop => s

/-- Execute a straight-line sequence of machine instructions left-to-right. -/
def execSeq (s : MachState) : List MachInst → MachState
  | []      => s
  | i :: is => execSeq (execInst s i) is

theorem execSeq_nil (s : MachState) : execSeq s [] = s := rfl

theorem execSeq_cons (s : MachState) (i : MachInst) (is : List MachInst) :
    execSeq s (i :: is) = execSeq (execInst s i) is := rfl

theorem execSeq_append (s : MachState) (xs ys : List MachInst) :
    execSeq s (xs ++ ys) = execSeq (execSeq s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (execInst s i)

theorem execInst_fault_sticky (s : MachState) (ins : MachInst) (hf : s.fault = true) :
    execInst s ins = s := by
  simp [execInst, hf]

theorem execSeq_fault_sticky (s : MachState) (seq : List MachInst) (hf : s.fault = true) :
    execSeq s seq = s := by
  induction seq generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [execSeq_cons, execInst_fault_sticky s i hf]
    exact ih s hf

/-- Every `MachInst` leaves the Perceus RC `heap` invariant. -/
theorem execInst_preserves_heap (s : MachState) (ins : MachInst) :
    (execInst s ins).heap = s.heap := by
  unfold execInst
  split
  · rfl
  · cases ins <;>
    simp [MachState.setReg, MachState.setRegFlags, MachState.setFlags, MachState.setMem]
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

theorem execSeq_preserves_heap (s : MachState) (seq : List MachInst) :
    (execSeq s seq).heap = s.heap := by
  induction seq generalizing s with
  | nil => rfl
  | cons i is ih =>
    rw [execSeq_cons, ih, execInst_preserves_heap]

/-- Optional register unconditionally defined (overwritten) by `ins`.
    Note: `cmovCC` is a conditional write so it does NOT unconditionally kill `dst`,
    and `setCC` only writes the low 8 bits so it reads the upper 56 bits of `dst`. -/
def instDefOpt (ins : MachInst) : Option Reg :=
  match ins with
  | .movRR dst _         | .movRI64 dst _       | .movRI32Z dst _
  | .xor32Self dst       | .movZX8 dst _        | .addRR dst _
  | .addRI dst _         | .subRR dst _         | .subRI dst _
  | .incR dst            | .decR dst            | .negR dst
  | .imulRI dst _ _      | .imulRR dst _        | .andRR dst _
  | .andRI dst _         | .and32RI dst _       | .orRR dst _
  | .orRI dst _          | .xorRR dst _         | .xorRI dst _
  | .shlRI dst _         | .shrRI dst _         | .sarRI dst _
  | .rorRI dst _         | .leaSib dst _ _ _ _  | .leaBaseDisp dst _ _
  | .andnRR dst _ _      | .blsiR dst _         | .blsrR dst _
  | .blsmskR dst _       | .bzhiRR dst _ _      | .rorxRI dst _ _
  | .loadPayload dst _   | .loadMem dst _ _     => some dst
  | .cmovCC _ _ _        | .setCC _ _
  | .cmpRR _ _           | .cmpRI _ _           | .testRR _ _
  | .storeMem _ _ _      | .nop                 => none

/-- Registers that `ins` may write (including conditional `cmovCC` and low-byte `setCC`). -/
def instMayWrite (ins : MachInst) (r : Reg) : Bool :=
  match ins with
  | .cmovCC _ dst _ | .setCC _ dst => decide (r = dst)
  | _ =>
    match instDefOpt ins with
    | some d => decide (r = d)
    | none   => false

/-- Registers read by `ins`. -/
def instUses (ins : MachInst) (r : Reg) : Bool :=
  match ins with
  | .movRR _ src          | .movZX8 _ src        | .imulRI _ src _
  | .blsiR _ src          | .blsrR _ src         | .blsmskR _ src
  | .rorxRI _ src _       | .loadPayload _ src   | .loadMem _ src _
  | .leaBaseDisp _ src _  => decide (r = src)
  | .movRI64 _ _          | .movRI32Z _ _        | .xor32Self _
  | .nop                  => false
  | .addRR dst src        | .subRR dst src       | .imulRR dst src
  | .andRR dst src        | .orRR dst src        | .xorRR dst src
  | .cmovCC _ dst src     | .storeMem dst _ src  => decide (r = dst) || decide (r = src)
  | .addRI dst _          | .subRI dst _         | .incR dst
  | .decR dst             | .negR dst            | .andRI dst _
  | .and32RI dst _        | .orRI dst _          | .xorRI dst _
  | .shlRI dst _          | .shrRI dst _         | .sarRI dst _
  | .rorRI dst _          | .setCC _ dst         | .cmpRI dst _ => decide (r = dst)
  | .leaSib _ base idx _ _ | .andnRR _ base idx  | .bzhiRR _ base idx
  | .cmpRR base idx       | .testRR base idx     => decide (r = base) || decide (r = idx)

/-- Flags read by `ins`. -/
def instReadsFlags (ins : MachInst) : FlagMask :=
  match ins with
  | .cmovCC cc _ _ | .setCC cc _ => ccFlagMask cc
  | .incR _ | .decR _ => ⟨false, false, false, true, false⟩
  | .shlRI _ k | .shrRI _ k | .sarRI _ k =>
      if k % 64 = 0 then FlagMask.all
      else if k % 64 = 1 then FlagMask.none
      else ⟨false, false, false, false, true⟩
  | .rorRI _ k =>
      if k % 64 = 0 then FlagMask.all
      else if k % 64 = 1 then ⟨true, true, true, false, false⟩
      else ⟨true, true, true, false, true⟩
  | _ => FlagMask.none

/-- Flags unconditionally overwritten (killed) by `ins`. -/
def instKillsFlags (ins : MachInst) : FlagMask :=
  match ins with
  | .xor32Self _ | .addRR _ _ | .addRI _ _ | .subRR _ _ | .subRI _ _
  | .negR _ | .imulRI _ _ _ | .imulRR _ _ | .andRR _ _ | .andRI _ _
  | .and32RI _ _ | .orRR _ _ | .orRI _ _ | .xorRR _ _ | .xorRI _ _
  | .andnRR _ _ _ | .blsiR _ _ | .blsrR _ _ | .blsmskR _ _ | .bzhiRR _ _ _
  | .cmpRR _ _ | .cmpRI _ _ | .testRR _ _ => FlagMask.all
  | .incR _ | .decR _ => ⟨true, true, true, false, true⟩
  | .shlRI _ k | .shrRI _ k | .sarRI _ k =>
      if k % 64 = 0 then FlagMask.none
      else if k % 64 = 1 then FlagMask.all
      else ⟨true, true, true, true, false⟩
  | .rorRI _ k =>
      if k % 64 = 0 then FlagMask.none
      else if k % 64 = 1 then ⟨false, false, false, true, true⟩
      else ⟨false, false, false, true, false⟩
  | _ => FlagMask.none

/-- Exact frame theorem: an instruction never modifies any register `r` with `instMayWrite ins r = false`. -/
theorem execInst_preserves_unwritten_reg (s : MachState) (ins : MachInst) (r : Reg)
    (hNoW : instMayWrite ins r = false) : (execInst s ins).regs r = s.regs r := by
  unfold execInst
  split
  · rfl
  · cases ins <;>
    simp only [instMayWrite, instDefOpt, decide_eq_false_iff_not] at hNoW
    all_goals
      try simp [MachState.setReg, MachState.setRegFlags, MachState.setFlags, MachState.setMem, hNoW]
    · split
      · simp [hNoW]
      · rfl
    · split
      · split
        · simp [hNoW]
        · rfl
      · rfl

/-- If `ins` only writes scalar registers (or writes no registers), it preserves `TaggedUnionPtrValid`. -/
theorem execInst_preserves_taggedUnionPtrValid (ty : RegTyping) (s : MachState) (ins : MachInst)
    (hScWrite : ∀ r, instMayWrite ins r = true → regIsScalar ty r = true)
    (hValid : TaggedUnionPtrValid ty s.regs s.heap) :
    TaggedUnionPtrValid ty (execInst s ins).regs (execInst s ins).heap := by
  rw [execInst_preserves_heap]
  have hNonSc : ∀ r, regIsScalar ty r = false → (execInst s ins).regs r = s.regs r := by
    intro r hr
    apply execInst_preserves_unwritten_reg
    cases hW : instMayWrite ins r
    · rfl
    · have hT := hScWrite r hW
      rw [hr] at hT
      contradiction
  have hNeSc : ∀ r, ty r ≠ .scalar → (execInst s ins).regs r = s.regs r := by
    intro r hr
    apply hNonSc
    unfold regIsScalar
    cases hty : ty r <;> rw [hty] at hr <;> simp at hr ⊢
  rcases hValid with ⟨hRc, hPayRc, hPayBox⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r k htr
    rw [hNeSc r (by rw [htr]; intro h; cases h)]
    exact hRc r k htr
  · intro rPay dom rTag k htPay
    rcases hPayRc rPay dom rTag k htPay with ⟨hDisj, htTag, hPtr⟩
    refine ⟨hDisj, htTag, ?_⟩
    rw [hNeSc rPay (by rw [htPay]; intro h; cases h),
        hNeSc rTag (by rw [htTag]; intro h; cases h)]
    exact hPtr
  · intro rPay dom rTag fields htPay
    rcases hPayBox rPay dom rTag fields htPay with ⟨hDisj, htTag, hPtr⟩
    refine ⟨hDisj, htTag, ?_⟩
    rw [hNeSc rPay (by rw [htPay]; intro h; cases h),
        hNeSc rTag (by rw [htTag]; intro h; cases h)]
    exact hPtr

/-- A `loadPayload dst ptrReg` on a valid `#singleNonAtom` or `#multiNonAtom` tagged-union
    payload pointer whose discriminator selects a pointer NEVER faults and loads `obj.payloadData`. -/
theorem loadPayload_tagged_union_safe (ty : RegTyping) (s : MachState)
    (dst rPay rTag : Reg) (dom : TagDomain) (k : Nat)
    (hNoFault : s.fault = false)
    (hValid : TaggedUnionPtrValid ty s.regs s.heap)
    (hTyPay : ty rPay = .unionPayload dom rTag (.rcHeapPtr k))
    (hTagSel : tagSelectsPtr dom (s.regs rTag) = true) :
    ∃ obj, s.heap (s.regs rPay) = some obj ∧
      (execInst s (.loadPayload dst rPay)).fault = false ∧
      (execInst s (.loadPayload dst rPay)).regs dst = obj.payloadData := by
  rcases hValid.2.1 rPay dom rTag k hTyPay with ⟨_, _, hPtr⟩
  rcases hPtr hTagSel with ⟨_, obj, hHeap, hLive, hRc, _⟩
  refine ⟨obj, hHeap, ?_, ?_⟩
  · simp [execInst, hNoFault, hHeap, hLive, hRc, MachState.setReg]
  · simp [execInst, hNoFault, hHeap, hLive, hRc, MachState.setReg]


/-! ============================================================================
    Part 3: Exact 64-Bit Bitvector & EFLAGS Algebraic Identities
    ============================================================================ -/

/-- Exact 1-step `LEA` constant-multiply identities (`*2, *3, *5, *9`). -/
theorem bv64_lea_mul2 (x : Word64) : x + x * (1#64 <<< 0) + 0#64 = x * 2#64 := by
  change x + x * 1#64 + 0#64 = x * 2#64
  bv_omega

theorem bv64_lea_mul3 (x : Word64) : x + x * (1#64 <<< 1) + 0#64 = x * 3#64 := by
  change x + x * 2#64 + 0#64 = x * 3#64
  bv_omega

theorem bv64_lea_mul5 (x : Word64) : x + x * (1#64 <<< 2) + 0#64 = x * 5#64 := by
  change x + x * 4#64 + 0#64 = x * 5#64
  bv_omega

theorem bv64_lea_mul9 (x : Word64) : x + x * (1#64 <<< 3) + 0#64 = x * 9#64 := by
  change x + x * 8#64 + 0#64 = x * 9#64
  bv_omega

/-- General 1-step `LEA` scale factor `1 + (1 << s)`. -/
def leaScaleFactor (s : Fin 4) : Word64 := 1#64 + (1#64 <<< s.val)

theorem bv64_lea_scale_mul (x : Word64) (s : Fin 4) :
    x + x * (1#64 <<< s.val) + 0#64 = x * leaScaleFactor s := by
  match s with
  | ⟨0, _⟩ => exact bv64_lea_mul2 x
  | ⟨1, _⟩ => exact bv64_lea_mul3 x
  | ⟨2, _⟩ => exact bv64_lea_mul5 x
  | ⟨3, _⟩ => exact bv64_lea_mul9 x

/-- General 2-step `LEA; LEA` chain: covers `*6, *10, *15, *18, *25, *27, *45, *81`. -/
theorem bv64_lea2_lea_mul (x : Word64) (s1 s2 : Fin 4) :
    let y := x + x * (1#64 <<< s1.val) + 0#64
    y + y * (1#64 <<< s2.val) + 0#64 = x * (leaScaleFactor s1 * leaScaleFactor s2) := by
  simp only
  rw [bv64_lea_scale_mul x s1, bv64_lea_scale_mul (x * leaScaleFactor s1) s2]
  exact BitVec.mul_assoc x (leaScaleFactor s1) (leaScaleFactor s2)

/-- General 2-step `LEA; SHL` chain: covers `*12, *20, *24, *36, *40, *48, *72, *80, *144`. -/
theorem bv64_lea2_shl_mul (x : Word64) (s1 : Fin 4) (sh : Nat) (hsh : sh < 64) :
    (x + x * (1#64 <<< s1.val) + 0#64) <<< (sh % 64) =
      x * (leaScaleFactor s1 * (1#64 <<< sh)) := by
  rw [Nat.mod_eq_of_lt hsh, bv64_lea_scale_mul x s1]
  have hshl : ∀ (v : Word64), v <<< sh = v * (1#64 <<< sh) := by
    intro v
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
  rw [hshl (x * leaScaleFactor s1)]
  exact BitVec.mul_assoc x (leaScaleFactor s1) (1#64 <<< sh)

/-- `shl` by `s : Fin 4` equals multiplication by `1#64 <<< s.val`. -/
theorem bv64_shl_fin4_eq_mul (x : Word64) (s : Fin 4) :
    x <<< (s.val % 64) = x * (1#64 <<< s.val) := by
  match s with
  | ⟨0, _⟩ => change x <<< 0 = x * 1#64; bv_omega
  | ⟨1, _⟩ => change x <<< 1 = x * 2#64; bv_omega
  | ⟨2, _⟩ => change x <<< 2 = x * 4#64; bv_omega
  | ⟨3, _⟩ => change x <<< 3 = x * 8#64; bv_omega

/-- 3-operand add `a + b + disp` equals `a + b * (1 <<< 0) + disp`. -/
theorem bv64_add3_lea (a b disp : Word64) :
    a + b + disp = a + b * (1#64 <<< 0) + disp := by
  change a + b + disp = a + b * 1#64 + disp
  bv_omega

/-- 2-operand add `a + b` equals `a + b * (1 <<< 0) + 0`. -/
theorem bv64_add2_lea (a b : Word64) :
    a + b = a + b * (1#64 <<< 0) + 0#64 := by
  change a + b = a + b * 1#64 + 0#64
  bv_omega

/-- `a - disp = a + (-disp)` for `subToLeaNeg`. -/
theorem bv64_sub_eq_add_neg (a disp : Word64) : a - disp = a + (-disp) := by bv_omega

/-- `a + 0 = a`. -/
theorem bv64_add_zero (a : Word64) : a + 0#64 = a := by bv_omega

/-- `x &&& x = x`. -/
theorem bv64_and_self (x : Word64) : x &&& x = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- `(x &&& m1) &&& m2 = x &&& (m1 &&& m2)`. -/
theorem bv64_and_assoc (x m1 m2 : Word64) : (x &&& m1) &&& m2 = x &&& (m1 &&& m2) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [Bool.and_assoc]

/-- 64-bit `and x m` with `m >>> 32 = 0` equals zero-extended 32-bit `and32`. -/
theorem bv64_and_u32_eq_and32 (x m : Word64) (hm : m >>> 32 = 0#64) :
    x &&& m = ((x.truncate 32) &&& (m.truncate 32)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h32 : i < 32
  · simp [BitVec.zeroExtend, BitVec.truncate, h32, hi]
  · have hm0 : m.getLsbD i = false := by
      have hbit := congrArg (fun v : Word64 => v.getLsbD (i - 32)) hm
      simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hbit
      have heq : 32 + (i - 32) = i := by omega
      rw [heq] at hbit
      exact hbit
    simp [BitVec.zeroExtend, BitVec.getLsbD_setWidth, h32, hm0]

/-- `lowByte64` of a zero-extended 32-bit word equals `lowByte32`. -/
theorem lowByte64_zeroExtend32 (r32 : Word32) :
    lowByte64 (r32.zeroExtend 64) = lowByte32 r32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h32 : i < 32 := by omega
  simp [lowByte64, lowByte32, BitVec.zeroExtend, BitVec.truncate, hi, h32]

/-- Zero-extended 32-bit word is `0#64` iff the 32-bit word is `0#32`. -/
theorem zeroExtend32_eq_zero_iff (r32 : Word32) :
    (r32.zeroExtend 64 == 0#64) = (r32 == 0#32) := by
  cases h : (r32 == 0#32)
  · simp only [beq_eq_false_iff_ne] at h ⊢
    intro h64
    apply h
    apply BitVec.eq_of_toNat_eq
    have hto := congrArg BitVec.toNat h64
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth] at hto
    have hlt : r32.toNat < 2 ^ 64 := Nat.lt_trans r32.isLt (by decide)
    rw [Nat.mod_eq_of_lt hlt] at hto
    exact hto
  · simp only [beq_iff_eq] at h ⊢
    subst h
    decide

/-- Exact 5-flag equality: `cmp x, 0` (`subFlags64 x 0`) produces the EXACT SAME 5 `EFLAGS`
    as `test x, x` (`logicFlags64 (x &&& x)`). -/
theorem subFlags64_zero_eq_logicFlags64_self (x : Word64) :
    subFlags64 x 0#64 = logicFlags64 (x &&& x) := by
  have hx : x - 0#64 = x := by bv_omega
  have ha : x &&& x = x := bv64_and_self x
  have hcf : decide (x.toNat < (0#64).toNat) = false := by
    simp [BitVec.toNat_ofNat]
  simp only [subFlags64, logicFlags64, hx, ha, hcf, bne_self_eq_false, Bool.and_false]

/-- For `#singleNonAtom` tagged unions, `tagSelectsPtr .singleNonAtom tag` is exact `ZF` of
    both `cmp tag, 0` and `test tag, tag`. -/
theorem singleNonAtom_tag_zf_eq (tag : Word64) :
    tagSelectsPtr .singleNonAtom tag = (subFlags64 tag 0#64).zf ∧
    tagSelectsPtr .singleNonAtom tag = (logicFlags64 (tag &&& tag)).zf := by
  rw [subFlags64_zero_eq_logicFlags64_self]
  have ha : tag &&& tag = tag := bv64_and_self tag
  have hbeq : (tag == 0#64) = decide (tag = 0#64) := by
    by_cases h : tag = 0#64
    · subst h; decide
    · simp [beq_eq_false_iff_ne.mpr h, h]
  simp [tagSelectsPtr, logicFlags64, ha, hbeq]

/-- `and64` with `m >>> 32 = 0` agrees with `and32` on all flags EXCEPT `SF` (`FlagMask.noSf`). -/
theorem logicFlags64_eq_logicFlags32_noSf (x m : Word64) (hm : m >>> 32 = 0#64) :
    FlagsEqOn FlagMask.noSf (logicFlags64 (x &&& m))
      (logicFlags32 ((x.truncate 32) &&& (m.truncate 32))) := by
  have hv := bv64_and_u32_eq_and32 x m hm
  rw [hv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _
    simp only [logicFlags64, logicFlags32, zeroExtend32_eq_zero_iff]
  · intro h
    simp [FlagMask.noSf] at h
  · intro _
    simp only [logicFlags64, logicFlags32, lowByte64_zeroExtend32]
  · intro _
    rfl
  · intro _
    rfl

/-! ============================================================================
    Part 4: Machine Superoptimizer Rewrite Rules (`MachRewriteRule`),
            Precondition Guards & Individual Rule Soundness Theorems
    ============================================================================ -/

/-- Host ISA and security configuration for `x64_superopt_mach.zed`. -/
structure SuperoptConfig where
  hostBmi1   : Bool
  hostBmi2   : Bool
  cryptosafe : Bool
  deriving DecidableEq, Repr

/-- Machine-level superoptimizer rewrite rules mirroring `x64_superopt_mach.zed`
    (`superopt.zed`, `superopt_peephole_core.zed`, and `x64_peephole.zed`). -/
inductive MachRewriteRule where
  | leaAdd3               (dst a b : Reg) (disp : Word64)
  | leaAdd2               (dst a b : Reg)
  | leaBaseDisp           (dst base : Reg) (disp : Word64)
  | subToLeaNeg           (dst src : Reg) (disp : Word64)
  | leaMul3               (dst src : Reg)
  | leaMul5               (dst src : Reg)
  | leaMul9               (dst src : Reg)
  | leaMul2StepLea        (dst src : Reg) (s1 s2 : Fin 4)
  | leaMul2StepShl        (dst src : Reg) (s1 : Fin 4) (sh : Nat)
  | leaShiftAdd           (dst base idx : Reg) (s : Fin 4) (disp : Word64)
  | movZeroToXor32        (dst : Reg)
  | cmpZeroToTest         (r : Reg)
  | redundantTestAfterAnd (r : Reg)
  | andAndFuse            (r : Reg) (m1 m2 : Word64)
  | and64ToAnd32          (r : Reg) (m : Word64)
  | rorToRorx             (dst src : Reg) (imm : Nat)
  | redundantSelfMov      (r : Reg)
  | addZeroElim           (r : Reg)
  deriving DecidableEq, Repr

/-- Original machine instruction sequence matched by `rule`. -/
def ruleSrc : MachRewriteRule → List MachInst
  | .leaAdd3 dst a b disp        => [.movRR dst a, .addRR dst b, .addRI dst disp]
  | .leaAdd2 dst a b             => [.movRR dst a, .addRR dst b]
  | .leaBaseDisp dst base disp   => [.movRR dst base, .addRI dst disp]
  | .subToLeaNeg dst src disp    => [.movRR dst src, .subRI dst disp]
  | .leaMul3 dst src             => [.imulRI dst src 3#64]
  | .leaMul5 dst src             => [.imulRI dst src 5#64]
  | .leaMul9 dst src             => [.imulRI dst src 9#64]
  | .leaMul2StepLea dst src s1 s2 =>
      [.imulRI dst src (leaScaleFactor s1 * leaScaleFactor s2)]
  | .leaMul2StepShl dst src s1 sh =>
      [.imulRI dst src (leaScaleFactor s1 * (1#64 <<< sh))]
  | .leaShiftAdd dst base idx s disp =>
      [.movRR dst idx, .shlRI dst s.val, .addRR dst base, .addRI dst disp]
  | .movZeroToXor32 dst          => [.movRI64 dst 0#64]
  | .cmpZeroToTest r             => [.cmpRI r 0#64]
  | .redundantTestAfterAnd r     => [.andRR r r, .testRR r r]
  | .andAndFuse r m1 m2          => [.andRI r m1, .andRI r m2]
  | .and64ToAnd32 r m            => [.andRI r m]
  | .rorToRorx dst src imm       => [.movRR dst src, .rorRI dst imm]
  | .redundantSelfMov r          => [.movRR r r]
  | .addZeroElim r               => [.addRI r 0#64]

/-- Superoptimized target machine instruction sequence emitted by `rule`. -/
def ruleDst : MachRewriteRule → List MachInst
  | .leaAdd3 dst a b disp        => [.leaSib dst a b ⟨0, by decide⟩ disp]
  | .leaAdd2 dst a b             => [.leaSib dst a b ⟨0, by decide⟩ 0#64]
  | .leaBaseDisp dst base disp   => [.leaBaseDisp dst base disp]
  | .subToLeaNeg dst src disp    => [.leaBaseDisp dst src (-disp)]
  | .leaMul3 dst src             => [.leaSib dst src src ⟨1, by decide⟩ 0#64]
  | .leaMul5 dst src             => [.leaSib dst src src ⟨2, by decide⟩ 0#64]
  | .leaMul9 dst src             => [.leaSib dst src src ⟨3, by decide⟩ 0#64]
  | .leaMul2StepLea dst src s1 s2 =>
      [.leaSib dst src src s1 0#64, .leaSib dst dst dst s2 0#64]
  | .leaMul2StepShl dst src s1 sh =>
      [.leaSib dst src src s1 0#64, .shlRI dst sh]
  | .leaShiftAdd dst base idx s disp => [.leaSib dst base idx s disp]
  | .movZeroToXor32 dst          => [.xor32Self dst]
  | .cmpZeroToTest r             => [.testRR r r]
  | .redundantTestAfterAnd r     => [.andRR r r]
  | .andAndFuse r m1 m2          => [.andRI r (m1 &&& m2)]
  | .and64ToAnd32 r m            => [.and32RI r (m.truncate 32)]
  | .rorToRorx dst src imm       => [.rorxRI dst src imm]
  | .redundantSelfMov _          => []
  | .addZeroElim _               => []

/-- Strict zero-trust precondition guard for `MachRewriteRule`. -/
def ruleGuard (cfg : SuperoptConfig) (liveFlags : FlagMask) (ty : RegTyping) :
    MachRewriteRule → Bool
  | .leaAdd3 dst _ b _ =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (dst ≠ b) &&
      decide (b ≠ RSP) && decide (liveFlags = FlagMask.none)
  | .leaAdd2 dst _ b =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (dst ≠ b) &&
      decide (b ≠ RSP) && decide (liveFlags = FlagMask.none)
  | .leaBaseDisp dst _ _ =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (liveFlags = FlagMask.none)
  | .subToLeaNeg dst _ _ =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (liveFlags = FlagMask.none)
  | .leaMul3 dst src =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (src ≠ RSP) &&
      decide (liveFlags = FlagMask.none)
  | .leaMul5 dst src =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (src ≠ RSP) &&
      decide (liveFlags = FlagMask.none)
  | .leaMul9 dst src =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (src ≠ RSP) &&
      decide (liveFlags = FlagMask.none)
  | .leaMul2StepLea dst src _ _ =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (dst ≠ RSP) &&
      decide (src ≠ RSP) && decide (liveFlags = FlagMask.none)
  | .leaMul2StepShl dst src _ sh =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (src ≠ RSP) &&
      decide (1 ≤ sh ∧ sh < 64) && decide (liveFlags = FlagMask.none)
  | .leaShiftAdd dst base idx _ _ =>
      !cfg.cryptosafe && regIsScalar ty dst && decide (dst ≠ base) &&
      decide (idx ≠ RSP) && decide (liveFlags = FlagMask.none)
  | .movZeroToXor32 dst =>
      regIsScalar ty dst && decide (liveFlags = FlagMask.none)
  | .cmpZeroToTest _ =>
      true
  | .redundantTestAfterAnd r =>
      regIsScalar ty r
  | .andAndFuse r _ _ =>
      regIsScalar ty r
  | .and64ToAnd32 r m =>
      regIsScalar ty r && decide (m >>> 32 = 0#64) && !liveFlags.sf
  | .rorToRorx dst _ imm =>
      cfg.hostBmi2 && regIsScalar ty dst && decide (imm < 64) &&
      decide (liveFlags = FlagMask.none)
  | .redundantSelfMov _ =>
      true
  | .addZeroElim _ =>
      decide (liveFlags = FlagMask.none)

/-- Helper: if two states agree on `fault`, `regs`, `mem`, and `heap` and `liveFlags = none`,
    they are `MachObsEq` for ANY `liveRegs` and `ty`. -/
theorem machObsEq_of_same_regs_dead_flags {lr : RegMask} {ty : RegTyping}
    {s1 s2 : MachState}
    (hfault : s1.fault = s2.fault)
    (hregs  : s1.regs = s2.regs)
    (hmem   : s1.mem = s2.mem)
    (hheap  : s1.heap = s2.heap) :
    MachObsEq lr FlagMask.none ty s1 s2 :=
  ⟨hfault, fun _ => ⟨fun r _ => congrFun hregs r, FlagsEqOn.none _ _, hmem, hheap,
   fun r _ => congrFun hregs r⟩⟩

/-- Rule 1 Soundness: `leaAdd3` (`mov dst, a; add dst, b; add dst, disp ~> lea dst, [a + b + disp]`). -/
theorem leaAdd3_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst a b : Reg) (disp : Word64) (hNe : dst ≠ b) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaAdd3 dst a b disp)))
      (execSeq s (ruleDst (.leaAdd3 dst a b disp))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    have hba : b ≠ dst := Ne.symm hNe
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags, hba]
      by_cases hrd : r = dst
      · subst hrd
        simp [bv64_add3_lea]
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 2 Soundness: `leaAdd2` (`mov dst, a; add dst, b ~> lea dst, [a + b]`). -/
theorem leaAdd2_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst a b : Reg) (hNe : dst ≠ b) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaAdd2 dst a b)))
      (execSeq s (ruleDst (.leaAdd2 dst a b))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    have hba : b ≠ dst := Ne.symm hNe
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags, hba]
      by_cases hrd : r = dst
      · subst hrd
        simp
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 3 Soundness: `leaBaseDisp` (`mov dst, base; add dst, disp ~> lea dst, [base + disp]`). -/
theorem leaBaseDisp_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst base : Reg) (disp : Word64) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaBaseDisp dst base disp)))
      (execSeq s (ruleDst (.leaBaseDisp dst base disp))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst <;> simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 4 Soundness: `subToLeaNeg` (`mov dst, src; sub dst, disp ~> lea dst, [src - disp]`). -/
theorem subToLeaNeg_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst src : Reg) (disp : Word64) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.subToLeaNeg dst src disp)))
      (execSeq s (ruleDst (.subToLeaNeg dst src disp))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst
      · subst hrd
        simp [bv64_sub_eq_add_neg]
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 5 Soundness: `leaMul3` (`imul dst, src, 3 ~> lea dst, [src + src*2]`). -/
theorem leaMul3_sound (lr : RegMask) (ty : RegTyping) (s : MachState) (dst src : Reg) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaMul3 dst src)))
      (execSeq s (ruleDst (.leaMul3 dst src))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst
      · subst hrd
        simp [(bv64_lea_mul3 (s.regs src)).symm]
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 6 Soundness: `leaMul5` (`imul dst, src, 5 ~> lea dst, [src + src*4]`). -/
theorem leaMul5_sound (lr : RegMask) (ty : RegTyping) (s : MachState) (dst src : Reg) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaMul5 dst src)))
      (execSeq s (ruleDst (.leaMul5 dst src))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst
      · subst hrd
        simp [(bv64_lea_mul5 (s.regs src)).symm]
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 7 Soundness: `leaMul9` (`imul dst, src, 9 ~> lea dst, [src + src*8]`). -/
theorem leaMul9_sound (lr : RegMask) (ty : RegTyping) (s : MachState) (dst src : Reg) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaMul9 dst src)))
      (execSeq s (ruleDst (.leaMul9 dst src))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp only [ruleSrc, ruleDst, execSeq, execInst, hff, Bool.false_eq_true, ite_false,
        MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst
      · subst hrd
        simp only [ite_true]
        exact (bv64_lea_mul9 (s.regs src)).symm
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 8 Soundness: 2-step `LEA; LEA` constant multiply (`*6, *10, *15, *18, *25, *27, *45, *81`). -/
theorem leaMul2StepLea_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst src : Reg) (s1 s2 : Fin 4) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaMul2StepLea dst src s1 s2)))
      (execSeq s (ruleDst (.leaMul2StepLea dst src s1 s2))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst
      · subst hrd
        simp [(bv64_lea2_lea_mul (s.regs src) s1 s2).symm]
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 9 Soundness: 2-step `LEA; SHL` constant multiply (`*12, *20, *24, *36, *40, *48, *72, *80, *144`). -/
theorem leaMul2StepShl_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst src : Reg) (s1 : Fin 4) (sh : Nat) (hsh : sh < 64) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaMul2StepShl dst src s1 sh)))
      (execSeq s (ruleDst (.leaMul2StepShl dst src s1 sh))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst
      · subst hrd
        simp [(bv64_lea2_shl_mul (s.regs src) s1 sh hsh).symm]
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 10 Soundness: `leaShiftAdd` (`mov dst, idx; shl dst, s; add dst, base; add dst, disp ~> lea`). -/
theorem leaShiftAdd_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst base idx : Reg) (sc : Fin 4) (disp : Word64) (hNe : dst ≠ base) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.leaShiftAdd dst base idx sc disp)))
      (execSeq s (ruleDst (.leaShiftAdd dst base idx sc disp))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    have hba : base ≠ dst := Ne.symm hNe
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags, hba]
      by_cases hrd : r = dst
      · subst hrd
        simp [bv64_shl_fin4_eq_mul]
        bv_omega
      · simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 11 Soundness: `movZeroToXor32` (`mov dst, 0 ~> xor32 dst, dst`) when EFLAGS dead. -/
theorem movZeroToXor32_sound (lr : RegMask) (ty : RegTyping) (s : MachState) (dst : Reg) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.movZeroToXor32 dst)))
      (execSeq s (ruleDst (.movZeroToXor32 dst))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 12 Soundness: `cmpZeroToTest` (`cmp r, 0 ~> test r, r`) is EXACT on ALL 5 EFLAGS
    and ALL registers (including `#singleNonAtom` tagged-union tag & payload registers!). -/
theorem cmpZeroToTest_exact_eq (s : MachState) (r : Reg) :
    execSeq s (ruleSrc (.cmpZeroToTest r)) = execSeq s (ruleDst (.cmpZeroToTest r)) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setFlags,
      subFlags64_zero_eq_logicFlags64_self]

theorem cmpZeroToTest_sound (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    (s : MachState) (r : Reg) :
    MachObsEq lr lf ty
      (execSeq s (ruleSrc (.cmpZeroToTest r)))
      (execSeq s (ruleDst (.cmpZeroToTest r))) := by
  rw [cmpZeroToTest_exact_eq]
  exact MachObsEq.refl _ _ _ _

/-- Rule 13 Soundness: `redundantTestAfterAnd` (`and r, r; test r, r ~> and r, r`) is EXACT. -/
theorem redundantTestAfterAnd_exact_eq (s : MachState) (r : Reg) :
    execSeq s (ruleSrc (.redundantTestAfterAnd r)) =
      execSeq s (ruleDst (.redundantTestAfterAnd r)) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags, MachState.setFlags]

theorem redundantTestAfterAnd_sound (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    (s : MachState) (r : Reg) :
    MachObsEq lr lf ty
      (execSeq s (ruleSrc (.redundantTestAfterAnd r)))
      (execSeq s (ruleDst (.redundantTestAfterAnd r))) := by
  rw [redundantTestAfterAnd_exact_eq]
  exact MachObsEq.refl _ _ _ _

/-- Rule 14 Soundness: `andAndFuse` (`and r, m1; and r, m2 ~> and r, (m1 & m2)`) is EXACT. -/
theorem andAndFuse_exact_eq (s : MachState) (r : Reg) (m1 m2 : Word64) :
    execSeq s (ruleSrc (.andAndFuse r m1 m2)) = execSeq s (ruleDst (.andAndFuse r m1 m2)) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    simp only [ruleSrc, ruleDst, execSeq, execInst, hff, Bool.false_eq_true, ite_false,
      MachState.setRegFlags]
    congr 1
    · funext x
      by_cases hxr : x = r
      · subst hxr
        simp [bv64_and_assoc]
      · simp [hxr]
    · simp [bv64_and_assoc]

theorem andAndFuse_sound (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    (s : MachState) (r : Reg) (m1 m2 : Word64) :
    MachObsEq lr lf ty
      (execSeq s (ruleSrc (.andAndFuse r m1 m2)))
      (execSeq s (ruleDst (.andAndFuse r m1 m2))) := by
  rw [andAndFuse_exact_eq]
  exact MachObsEq.refl _ _ _ _

/-- Rule 15 Soundness: `and64ToAnd32` (`and r, m ~> and32 r, m32`) when `m >>> 32 = 0` and
    `SF` is dead (`lf.sf = false`). -/
theorem and64ToAnd32_sound (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    (s : MachState) (r : Reg) (m : Word64)
    (hm : m >>> 32 = 0#64) (hNoSf : lf.sf = false) :
    MachObsEq lr lf ty
      (execSeq s (ruleSrc (.and64ToAnd32 r m)))
      (execSeq s (ruleDst (.and64ToAnd32 r m))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    have hle : FlagMask.Le lf FlagMask.noSf := by
      refine ⟨fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      intro hs
      rw [hNoSf] at hs
      contradiction
    have hregs : (execSeq s (ruleSrc (.and64ToAnd32 r m))).regs =
        (execSeq s (ruleDst (.and64ToAnd32 r m))).regs := by
      funext x
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]
      by_cases hxr : x = r
      · subst hxr
        simp [bv64_and_u32_eq_and32 (s.regs x) m hm]
      · simp [hxr]
    refine ⟨?_, fun _ => ⟨fun x _ => congrFun hregs x, ?_, ?_, ?_, fun x _ => congrFun hregs x⟩⟩
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]
    · simp only [ruleSrc, ruleDst, execSeq, execInst, hff, Bool.false_eq_true, ite_false,
        MachState.setRegFlags]
      exact (logicFlags64_eq_logicFlags32_noSf (s.regs r) m hm).mono hle
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]

/-- Rule 16 Soundness: `rorToRorx` (`mov dst, src; ror dst, imm ~> rorx dst, src, imm`). -/
theorem rorToRorx_sound (lr : RegMask) (ty : RegTyping) (s : MachState)
    (dst src : Reg) (imm : Nat) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.rorToRorx dst src imm)))
      (execSeq s (ruleDst (.rorToRorx dst src imm))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · funext r
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
      by_cases hrd : r = dst <;> simp [hrd]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setReg, MachState.setRegFlags]

/-- Rule 17 Soundness: `redundantSelfMov` (`mov r, r ~> []`) is EXACT on ALL states. -/
theorem redundantSelfMov_exact_eq (s : MachState) (r : Reg) :
    execSeq s (ruleSrc (.redundantSelfMov r)) = execSeq s (ruleDst (.redundantSelfMov r)) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    cases s with
    | mk regs eflags mem heap fault =>
      simp only at hff
      subst hff
      simp only [ruleSrc, ruleDst, execSeq, execInst, Bool.false_eq_true, ite_false,
        MachState.setReg]
      congr 1
      funext x
      by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr]

theorem redundantSelfMov_sound (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    (s : MachState) (r : Reg) :
    MachObsEq lr lf ty
      (execSeq s (ruleSrc (.redundantSelfMov r)))
      (execSeq s (ruleDst (.redundantSelfMov r))) := by
  rw [redundantSelfMov_exact_eq]
  exact MachObsEq.refl _ _ _ _

/-- Rule 18 Soundness: `addZeroElim` (`add r, 0 ~> []`) when EFLAGS dead. -/
theorem addZeroElim_sound (lr : RegMask) (ty : RegTyping) (s : MachState) (r : Reg) :
    MachObsEq lr FlagMask.none ty
      (execSeq s (ruleSrc (.addZeroElim r)))
      (execSeq s (ruleDst (.addZeroElim r))) := by
  by_cases hf : s.fault = true
  · rw [execSeq_fault_sticky s _ hf, execSeq_fault_sticky s _ hf]
    exact MachObsEq.refl _ _ _ _
  · have hff : s.fault = false := Bool.eq_false_iff.mpr hf
    apply machObsEq_of_same_regs_dead_flags
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]
    · funext x
      simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]
      by_cases hxr : x = r
      · subst hxr; simp
      · simp [hxr]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]
    · simp [ruleSrc, ruleDst, execSeq, execInst, hff, MachState.setRegFlags]

/-- Unified Master Rule Soundness Theorem: every guarded `MachRewriteRule` preserves
    `MachObsEq lr lf ty` (live registers, live EFLAGS, memory, Perceus heap, and all
    non-scalar tagged-union / RC-pointer / frame-pointer registers). -/
theorem machRewriteRule_sound (cfg : SuperoptConfig) (lr : RegMask) (lf : FlagMask)
    (ty : RegTyping) (rule : MachRewriteRule) (s : MachState)
    (hGuard : ruleGuard cfg lf ty rule = true) :
    MachObsEq lr lf ty (execSeq s (ruleSrc rule)) (execSeq s (ruleDst rule)) := by
  cases rule with
  | leaAdd3 dst a b disp =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨⟨_, _⟩, hNe⟩, _⟩, hLf⟩
      subst hLf
      exact leaAdd3_sound lr ty s dst a b disp hNe
  | leaAdd2 dst a b =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨⟨_, _⟩, hNe⟩, _⟩, hLf⟩
      subst hLf
      exact leaAdd2_sound lr ty s dst a b hNe
  | leaBaseDisp dst base disp =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨_, _⟩, hLf⟩
      subst hLf
      exact leaBaseDisp_sound lr ty s dst base disp
  | subToLeaNeg dst src disp =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨_, _⟩, hLf⟩
      subst hLf
      exact subToLeaNeg_sound lr ty s dst src disp
  | leaMul3 dst src =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨_, _⟩, _⟩, hLf⟩
      subst hLf
      exact leaMul3_sound lr ty s dst src
  | leaMul5 dst src =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨_, _⟩, _⟩, hLf⟩
      subst hLf
      exact leaMul5_sound lr ty s dst src
  | leaMul9 dst src =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨_, _⟩, _⟩, hLf⟩
      subst hLf
      exact leaMul9_sound lr ty s dst src
  | leaMul2StepLea dst src s1 s2 =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hLf⟩
      subst hLf
      exact leaMul2StepLea_sound lr ty s dst src s1 s2
  | leaMul2StepShl dst src s1 sh =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨⟨_, _⟩, _⟩, ⟨_, hsh⟩⟩, hLf⟩
      subst hLf
      exact leaMul2StepShl_sound lr ty s dst src s1 sh hsh
  | leaShiftAdd dst base idx sc disp =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨⟨_, _⟩, hNe⟩, _⟩, hLf⟩
      subst hLf
      exact leaShiftAdd_sound lr ty s dst base idx sc disp hNe
  | movZeroToXor32 dst =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨_, hLf⟩
      subst hLf
      exact movZeroToXor32_sound lr ty s dst
  | cmpZeroToTest r =>
      exact cmpZeroToTest_sound lr lf ty s r
  | redundantTestAfterAnd r =>
      exact redundantTestAfterAnd_sound lr lf ty s r
  | andAndFuse r m1 m2 =>
      exact andAndFuse_sound lr lf ty s r m1 m2
  | and64ToAnd32 r m =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hGuard
      rcases hGuard with ⟨⟨_, hm⟩, hNoSf⟩
      exact and64ToAnd32_sound lr lf ty s r m hm hNoSf
  | rorToRorx dst src imm =>
      simp only [ruleGuard, Bool.and_eq_true, decide_eq_true_eq] at hGuard
      rcases hGuard with ⟨⟨⟨_, _⟩, _⟩, hLf⟩
      subst hLf
      exact rorToRorx_sound lr ty s dst src imm
  | redundantSelfMov r =>
      exact redundantSelfMov_sound lr lf ty s r
  | addZeroElim r =>
      simp only [ruleGuard, decide_eq_true_eq] at hGuard
      subst hGuard
      exact addZeroElim_sound lr ty s r

/-- Every guarded `MachRewriteRule` preserves `TaggedUnionPtrValid ty` from initial state `s`
    through its target sequence `ruleDst rule`! -/
theorem machRewriteRule_preserves_taggedUnionPtrValid (cfg : SuperoptConfig) (lf : FlagMask)
    (ty : RegTyping) (rule : MachRewriteRule) (s : MachState)
    (hGuard : ruleGuard cfg lf ty rule = true)
    (hValid : TaggedUnionPtrValid ty s.regs s.heap) :
    TaggedUnionPtrValid ty (execSeq s (ruleDst rule)).regs (execSeq s (ruleDst rule)).heap := by
  have hStep : ∀ (ins : MachInst), (∀ r, instMayWrite ins r = true → regIsScalar ty r = true) →
      ∀ st, TaggedUnionPtrValid ty st.regs st.heap →
        TaggedUnionPtrValid ty (execInst st ins).regs (execInst st ins).heap :=
    fun ins hW st hv => execInst_preserves_taggedUnionPtrValid ty st ins hW hv
  cases rule with
  | leaAdd3 dst a b disp =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.1.1.2) s hValid
  | leaAdd2 dst a b =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.1.1.2) s hValid
  | leaBaseDisp dst base disp =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.2) s hValid
  | subToLeaNeg dst src disp =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.2) s hValid
  | leaMul3 dst src =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.1.2) s hValid
  | leaMul5 dst src =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.1.2) s hValid
  | leaMul9 dst src =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.1.2) s hValid
  | leaMul2StepLea dst src s1 s2 =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      have hSc : regIsScalar ty dst = true := hGuard.1.1.1.2
      have hv1 := hStep (.leaSib dst src src s1 0#64)
        (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hSc) s hValid
      exact hStep (.leaSib dst dst dst s2 0#64)
        (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hSc) _ hv1
  | leaMul2StepShl dst src s1 sh =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      have hSc : regIsScalar ty dst = true := hGuard.1.1.1.2
      have hv1 := hStep (.leaSib dst src src s1 0#64)
        (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hSc) s hValid
      exact hStep (.shlRI dst sh)
        (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hSc) _ hv1
  | leaShiftAdd dst base idx sc disp =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1.1.1.2) s hValid
  | movZeroToXor32 dst =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro r hr; simp [instMayWrite, instDefOpt] at hr; subst hr; exact hGuard.1) s hValid
  | cmpZeroToTest r =>
      exact hStep _ (by intro x hx; simp [instMayWrite, instDefOpt] at hx) s hValid
  | redundantTestAfterAnd r =>
      simp only [ruleGuard] at hGuard
      exact hStep _ (by intro x hx; simp [instMayWrite, instDefOpt] at hx; subst hx; exact hGuard) s hValid
  | andAndFuse r m1 m2 =>
      simp only [ruleGuard] at hGuard
      exact hStep _ (by intro x hx; simp [instMayWrite, instDefOpt] at hx; subst hx; exact hGuard) s hValid
  | and64ToAnd32 r m =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro x hx; simp [instMayWrite, instDefOpt] at hx; subst hx; exact hGuard.1.1) s hValid
  | rorToRorx dst src imm =>
      simp only [ruleGuard, Bool.and_eq_true] at hGuard
      exact hStep _ (by intro x hx; simp [instMayWrite, instDefOpt] at hx; subst hx; exact hGuard.1.1.2) s hValid
  | redundantSelfMov r =>
      exact hValid
  | addZeroElim r =>
      exact hValid


/-! ============================================================================
    Part 5: Backward Live-Register & Live-EFLAGS Dataflow, Contextual Congruence,
            End-to-End Pass Driver & Tagged-Union Unwrap Safety
    ============================================================================ -/

/-- Backward register liveness transfer across a single `MachInst`:
    `liveRegsBefore ins liveAfter = (liveAfter \ def(ins)) ∪ uses(ins)`. -/
def liveRegsBefore (ins : MachInst) (liveAfter : RegMask) : RegMask :=
  let afterKill : RegMask :=
    match instDefOpt ins with
    | some d => RegMask.remove liveAfter d
    | none   => liveAfter
  RegMask.union afterKill (instUses ins)

/-- Backward EFLAGS liveness transfer across a single `MachInst`:
    `liveFlagsBefore ins liveAfter = (liveAfter \ kills(ins)) ∪ reads(ins)`. -/
def liveFlagsBefore (ins : MachInst) (liveAfter : FlagMask) : FlagMask :=
  FlagMask.union (FlagMask.diff liveAfter (instKillsFlags ins)) (instReadsFlags ins)

/-- Backward register liveness across a straight-line instruction sequence. -/
def liveRegsSeq : List MachInst → RegMask → RegMask
  | [],      lr => lr
  | i :: is, lr => liveRegsBefore i (liveRegsSeq is lr)

/-- Backward EFLAGS liveness across a straight-line instruction sequence. -/
def liveFlagsSeq : List MachInst → FlagMask → FlagMask
  | [],      lf => lf
  | i :: is, lf => liveFlagsBefore i (liveFlagsSeq is lf)

theorem liveRegsSeq_nil (lr : RegMask) : liveRegsSeq [] lr = lr := rfl
theorem liveFlagsSeq_nil (lf : FlagMask) : liveFlagsSeq [] lf = lf := rfl

theorem liveRegsSeq_append (xs ys : List MachInst) (lr : RegMask) :
    liveRegsSeq (xs ++ ys) lr = liveRegsSeq xs (liveRegsSeq ys lr) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
      simp only [List.cons_append, liveRegsSeq, ih]

theorem liveFlagsSeq_append (xs ys : List MachInst) (lf : FlagMask) :
    liveFlagsSeq (xs ++ ys) lf = liveFlagsSeq xs (liveFlagsSeq ys lf) := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
      simp only [List.cons_append, liveFlagsSeq, ih]

/-- Helper: `FlagsEqOn (liveFlagsBefore ins lf)` implies `FlagsEqOn (instReadsFlags ins)`. -/
theorem flagsEqOn_reads_of_before (ins : MachInst) (lf : FlagMask) {f1 f2 : EFlags}
    (h : FlagsEqOn (liveFlagsBefore ins lf) f1 f2) :
    FlagsEqOn (instReadsFlags ins) f1 f2 := by
  rcases h with ⟨hz, hs, hp, hc, ho⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hr; apply hz; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply hs; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply hp; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply hc; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply ho; simp [liveFlagsBefore, FlagMask.union, hr]

/-- Helper: `FlagsEqOn (liveFlagsBefore ins lf)` implies `FlagsEqOn (lf \ kills(ins))`. -/
theorem flagsEqOn_diff_of_before (ins : MachInst) (lf : FlagMask) {f1 f2 : EFlags}
    (h : FlagsEqOn (liveFlagsBefore ins lf) f1 f2) :
    FlagsEqOn (FlagMask.diff lf (instKillsFlags ins)) f1 f2 := by
  rcases h with ⟨hz, hs, hp, hc, ho⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hr; apply hz; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply hs; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply hp; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply hc; simp [liveFlagsBefore, FlagMask.union, hr]
  · intro hr; apply ho; simp [liveFlagsBefore, FlagMask.union, hr]

/-- Helper: `MachObsEq` on `liveRegsBefore ins lr` implies agreement on `instUses ins`. -/
theorem reg_eq_of_uses {lr : RegMask} {lf : FlagMask} {ty : RegTyping} {s1 s2 : MachState}
    (ins : MachInst) (hNoF : s1.fault = false)
    (h : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2)
    (r : Reg) (hu : instUses ins r = true) : s1.regs r = s2.regs r := by
  apply (h.2 hNoF).1 r
  simp [liveRegsBefore, RegMask.union, hu]

/-- Helper: register agreement for `r ≠ d` when `instDefOpt ins = some d`. -/
theorem reg_eq_of_live_ne_def {lr : RegMask} {lf : FlagMask} {ty : RegTyping} {s1 s2 : MachState}
    (ins : MachInst) (d : Reg) (hdef : instDefOpt ins = some d) (hNoF : s1.fault = false)
    (h : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2)
    (r : Reg) (hlr : lr r = true) (hne : r ≠ d) : s1.regs r = s2.regs r := by
  apply (h.2 hNoF).1 r
  simp [liveRegsBefore, hdef, RegMask.union, RegMask.remove, hne, hlr]

/-- Helper: register agreement when `instDefOpt ins = none`. -/
theorem reg_eq_of_live_no_def {lr : RegMask} {lf : FlagMask} {ty : RegTyping} {s1 s2 : MachState}
    (ins : MachInst) (hdef : instDefOpt ins = none) (hNoF : s1.fault = false)
    (h : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2)
    (r : Reg) (hlr : lr r = true) : s1.regs r = s2.regs r := by
  apply (h.2 hNoF).1 r
  simp [liveRegsBefore, hdef, RegMask.union, hlr]

/-- Helper: build `MachObsEq` after `setReg dst v` with identical values and flag-neutral op. -/
theorem machObsEq_setReg_step {lr : RegMask} {lf : FlagMask} {ty : RegTyping}
    {s1 s2 : MachState} (ins : MachInst) (dst : Reg) (v1 v2 : Word64)
    (hNoF : s1.fault = false)
    (hdef : instDefOpt ins = some dst)
    (hKillNone : instKillsFlags ins = FlagMask.none)
    (hObs : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2)
    (hv : v1 = v2) :
    MachObsEq lr lf ty (s1.setReg dst v1) (s2.setReg dst v2) := by
  subst hv
  have hBody := hObs.2 hNoF
  have hfl : FlagsEqOn lf s1.eflags s2.eflags := by
    have hd := flagsEqOn_diff_of_before ins lf hBody.2.1
    rw [hKillNone] at hd
    simp only [FlagMask.diff, FlagMask.none, Bool.not_false, Bool.and_true] at hd
    exact hd
  refine ⟨hObs.1, fun _ => ⟨?_, hfl, hBody.2.2.1, hBody.2.2.2.1, ?_⟩⟩
  · intro r hlr
    simp only [MachState.setReg]
    by_cases hrd : r = dst
    · simp [hrd]
    · simp [hrd]
      exact reg_eq_of_live_ne_def ins dst hdef hNoF hObs r hlr hrd
  · intro r hns
    simp only [MachState.setReg]
    by_cases hrd : r = dst
    · simp [hrd]
    · simp [hrd]
      exact hBody.2.2.2.2 r hns

/-- Helper: build `MachObsEq` after `setRegFlags dst v f` with identical values and `FlagsEqOn lf`. -/
theorem machObsEq_setRegFlags_step {lr : RegMask} {lf : FlagMask} {ty : RegTyping}
    {s1 s2 : MachState} (ins : MachInst) (dst : Reg) (v1 v2 : Word64) (f1 f2 : EFlags)
    (hNoF : s1.fault = false)
    (hdef : instDefOpt ins = some dst)
    (hObs : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2)
    (hv : v1 = v2) (hf : FlagsEqOn lf f1 f2) :
    MachObsEq lr lf ty (s1.setRegFlags dst v1 f1) (s2.setRegFlags dst v2 f2) := by
  subst hv
  have hBody := hObs.2 hNoF
  refine ⟨hObs.1, fun _ => ⟨?_, hf, hBody.2.2.1, hBody.2.2.2.1, ?_⟩⟩
  · intro r hlr
    simp only [MachState.setRegFlags]
    by_cases hrd : r = dst
    · simp [hrd]
    · simp [hrd]
      exact reg_eq_of_live_ne_def ins dst hdef hNoF hObs r hlr hrd
  · intro r hns
    simp only [MachState.setRegFlags]
    by_cases hrd : r = dst
    · simp [hrd]
    · simp [hrd]
      exact hBody.2.2.2.2 r hns

/-- Helper: build `MachObsEq` after `setFlags f` when `instDefOpt ins = none`. -/
theorem machObsEq_setFlags_step {lr : RegMask} {lf : FlagMask} {ty : RegTyping}
    {s1 s2 : MachState} (ins : MachInst) (f1 f2 : EFlags)
    (hNoF : s1.fault = false)
    (hdef : instDefOpt ins = none)
    (hObs : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2)
    (hf : FlagsEqOn lf f1 f2) :
    MachObsEq lr lf ty (s1.setFlags f1) (s2.setFlags f2) := by
  have hBody := hObs.2 hNoF
  refine ⟨hObs.1, fun _ => ⟨?_, hf, hBody.2.2.1, hBody.2.2.2.1, hBody.2.2.2.2⟩⟩
  intro r hlr
  exact reg_eq_of_live_no_def ins hdef hNoF hObs r hlr

/-- Helper: `FlagsEqOn` for `shlFlags64` / `shrFlags64` / `sarFlags64` when inputs agree. -/
theorem shlFlags64_eq_on {lf : FlagMask} {f1 f2 : EFlags} (x : Word64) (k : Nat)
    (hBef : FlagsEqOn (liveFlagsBefore (.shlRI RAX k) lf) f1 f2) :
    FlagsEqOn lf (shlFlags64 f1 x k) (shlFlags64 f2 x k) := by
  by_cases h0 : k % 64 = 0
  · have hr := flagsEqOn_reads_of_before (.shlRI RAX k) lf hBef
    simp [instReadsFlags, h0] at hr
    simp only [shlFlags64, h0, ite_true]
    exact hr.mono (FlagMask.le_all lf)
  · by_cases h1 : k % 64 = 1
    · simp only [shlFlags64, h1, ite_true]
      exact FlagsEqOn.refl lf _
    · have hr := flagsEqOn_reads_of_before (.shlRI RAX k) lf hBef
      simp [instReadsFlags, h1, FlagsEqOn] at hr
      simp only [shlFlags64, h0, h1, ite_false, hr]
      exact FlagsEqOn.refl lf _

theorem shrFlags64_eq_on {lf : FlagMask} {f1 f2 : EFlags} (x : Word64) (k : Nat)
    (hBef : FlagsEqOn (liveFlagsBefore (.shrRI RAX k) lf) f1 f2) :
    FlagsEqOn lf (shrFlags64 f1 x k) (shrFlags64 f2 x k) := by
  by_cases h0 : k % 64 = 0
  · have hr := flagsEqOn_reads_of_before (.shrRI RAX k) lf hBef
    simp [instReadsFlags, h0] at hr
    simp only [shrFlags64, h0, ite_true]
    exact hr.mono (FlagMask.le_all lf)
  · by_cases h1 : k % 64 = 1
    · simp only [shrFlags64, h1, ite_true]
      exact FlagsEqOn.refl lf _
    · have hr := flagsEqOn_reads_of_before (.shrRI RAX k) lf hBef
      simp [instReadsFlags, h0, h1, FlagsEqOn] at hr
      simp only [shrFlags64, h0, h1, ite_false, hr]
      exact FlagsEqOn.refl lf _

theorem sarFlags64_eq_on {lf : FlagMask} {f1 f2 : EFlags} (x : Word64) (k : Nat)
    (hBef : FlagsEqOn (liveFlagsBefore (.sarRI RAX k) lf) f1 f2) :
    FlagsEqOn lf (sarFlags64 f1 x k) (sarFlags64 f2 x k) := by
  by_cases h0 : k % 64 = 0
  · have hr := flagsEqOn_reads_of_before (.sarRI RAX k) lf hBef
    simp [instReadsFlags, h0] at hr
    simp only [sarFlags64, h0, ite_true]
    exact hr.mono (FlagMask.le_all lf)
  · by_cases h1 : k % 64 = 1
    · simp only [sarFlags64, h1, ite_true]
      exact FlagsEqOn.refl lf _
    · have hr := flagsEqOn_reads_of_before (.sarRI RAX k) lf hBef
      simp [instReadsFlags, h0, h1, FlagsEqOn] at hr
      simp only [sarFlags64, h0, h1, ite_false, hr]
      exact FlagsEqOn.refl lf _

theorem rorFlags64_eq_on {lf : FlagMask} {f1 f2 : EFlags} (x : Word64) (k : Nat)
    (hBef : FlagsEqOn (liveFlagsBefore (.rorRI RAX k) lf) f1 f2) :
    FlagsEqOn lf (rorFlags64 f1 x k) (rorFlags64 f2 x k) := by
  by_cases h0 : k % 64 = 0
  · have hr := flagsEqOn_reads_of_before (.rorRI RAX k) lf hBef
    simp [instReadsFlags, h0] at hr
    simp only [rorFlags64, h0, ite_true]
    exact hr.mono (FlagMask.le_all lf)
  · by_cases h1 : k % 64 = 1
    · have hr := flagsEqOn_reads_of_before (.rorRI RAX k) lf hBef
      simp [instReadsFlags, h1, FlagsEqOn] at hr
      simp only [rorFlags64, h1, ite_true]
      refine ⟨fun _ => hr.1, fun _ => hr.2.1, fun _ => hr.2.2, fun _ => rfl, fun _ => rfl⟩
    · have hr := flagsEqOn_reads_of_before (.rorRI RAX k) lf hBef
      simp [instReadsFlags, h0, h1, FlagsEqOn] at hr
      simp only [rorFlags64, h0, h1, ite_false]
      refine ⟨fun _ => hr.1, fun _ => hr.2.1, fun _ => hr.2.2.1, fun _ => rfl, fun _ => hr.2.2.2⟩

/-- Single-Instruction Backward Liveness Soundness Theorem:
    if `s1` and `s2` agree on `(liveRegsBefore ins lr, liveFlagsBefore ins lf, ty)`, then
    `execInst s1 ins` and `execInst s2 ins` agree on `(lr, lf, ty)`. -/
theorem execInst_live_sound (ins : MachInst) (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    {s1 s2 : MachState}
    (hObs : MachObsEq (liveRegsBefore ins lr) (liveFlagsBefore ins lf) ty s1 s2) :
    MachObsEq lr lf ty (execInst s1 ins) (execInst s2 ins) := by
  by_cases hf1 : s1.fault = true
  · have hf2 : s2.fault = true := hObs.1.symm.trans hf1
    rw [execInst_fault_sticky s1 ins hf1, execInst_fault_sticky s2 ins hf2]
    exact ⟨hf1.trans hf2.symm, fun h => by rw [hf1] at h; cases h⟩
  · have hNoF1 : s1.fault = false := Bool.eq_false_iff.mpr hf1
    have hNoF2 : s2.fault = false := hObs.1.symm.trans hNoF1
    have hBody := hObs.2 hNoF1
    cases ins with
    | movRR dst src =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.movRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.movRR dst src) dst _ _ hNoF1 rfl rfl hObs hs
    | movRI64 dst imm =>
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.movRI64 dst imm) dst _ _ hNoF1 rfl rfl hObs rfl
    | movRI32Z dst imm =>
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.movRI32Z dst imm) dst _ _ hNoF1 rfl rfl hObs rfl
    | xor32Self dst =>
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.xor32Self dst) dst _ _ _ _ hNoF1 rfl hObs rfl
          (FlagsEqOn.refl lf _)
    | movZX8 dst src =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.movZX8 dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.movZX8 dst src) dst _ _ hNoF1 rfl rfl hObs (by rw [hs])
    | addRR dst src =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.addRR dst src) hNoF1 hObs dst (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.addRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.addRR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd, hs]) (FlagsEqOn.of_eq lf (by rw [hd, hs]))
    | addRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.addRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.addRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | subRR dst src =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.subRR dst src) hNoF1 hObs dst (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.subRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.subRR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd, hs]) (FlagsEqOn.of_eq lf (by rw [hd, hs]))
    | subRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.subRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.subRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | incR dst =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.incR dst) hNoF1 hObs dst (by simp [instUses])
        have hcf : s1.eflags.cf = s2.eflags.cf := by
          have hr := flagsEqOn_reads_of_before (.incR dst) lf hBody.2.1
          simp [instReadsFlags, FlagsEqOn] at hr
          exact hr
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.incR dst) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd, hcf]))
    | decR dst =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.decR dst) hNoF1 hObs dst (by simp [instUses])
        have hcf : s1.eflags.cf = s2.eflags.cf := by
          have hr := flagsEqOn_reads_of_before (.decR dst) lf hBody.2.1
          simp [instReadsFlags, FlagsEqOn] at hr
          exact hr
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.decR dst) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd, hcf]))
    | negR dst =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.negR dst) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.negR dst) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | imulRI dst src imm =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.imulRI dst src imm) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.imulRI dst src imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hs]) (FlagsEqOn.of_eq lf (by rw [hs]))
    | imulRR dst src =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.imulRR dst src) hNoF1 hObs dst (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.imulRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.imulRR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd, hs]) (FlagsEqOn.of_eq lf (by rw [hd, hs]))
    | andRR dst src =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.andRR dst src) hNoF1 hObs dst (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.andRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.andRR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd, hs]) (FlagsEqOn.of_eq lf (by rw [hd, hs]))
    | andRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.andRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.andRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | and32RI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.and32RI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.and32RI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | orRR dst src =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.orRR dst src) hNoF1 hObs dst (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.orRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.orRR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd, hs]) (FlagsEqOn.of_eq lf (by rw [hd, hs]))
    | orRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.orRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.orRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | xorRR dst src =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.xorRR dst src) hNoF1 hObs dst (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.xorRR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.xorRR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd, hs]) (FlagsEqOn.of_eq lf (by rw [hd, hs]))
    | xorRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.xorRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.xorRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (FlagsEqOn.of_eq lf (by rw [hd]))
    | shlRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.shlRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.shlRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (by rw [hd]; exact shlFlags64_eq_on (s2.regs dst) imm hBody.2.1)
    | shrRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.shrRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.shrRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (by rw [hd]; exact shrFlags64_eq_on (s2.regs dst) imm hBody.2.1)
    | sarRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.sarRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.sarRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (by rw [hd]; exact sarFlags64_eq_on (s2.regs dst) imm hBody.2.1)
    | rorRI dst imm =>
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.rorRI dst imm) hNoF1 hObs dst (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.rorRI dst imm) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hd]) (by rw [hd]; exact rorFlags64_eq_on (s2.regs dst) imm hBody.2.1)
    | leaSib dst base idx scale disp =>
        have hb : s1.regs base = s2.regs base :=
          reg_eq_of_uses (.leaSib dst base idx scale disp) hNoF1 hObs base (by simp [instUses])
        have hi : s1.regs idx = s2.regs idx :=
          reg_eq_of_uses (.leaSib dst base idx scale disp) hNoF1 hObs idx (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.leaSib dst base idx scale disp) dst _ _ hNoF1 rfl rfl hObs
          (by rw [hb, hi])
    | leaBaseDisp dst base disp =>
        have hb : s1.regs base = s2.regs base :=
          reg_eq_of_uses (.leaBaseDisp dst base disp) hNoF1 hObs base (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.leaBaseDisp dst base disp) dst _ _ hNoF1 rfl rfl hObs
          (by rw [hb])
    | andnRR dst a b =>
        have ha : s1.regs a = s2.regs a :=
          reg_eq_of_uses (.andnRR dst a b) hNoF1 hObs a (by simp [instUses])
        have hb : s1.regs b = s2.regs b :=
          reg_eq_of_uses (.andnRR dst a b) hNoF1 hObs b (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.andnRR dst a b) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [ha, hb]) (FlagsEqOn.of_eq lf (by rw [ha, hb]))
    | blsiR dst src =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.blsiR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.blsiR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hs]) (FlagsEqOn.of_eq lf (by rw [hs]))
    | blsrR dst src =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.blsrR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.blsrR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hs]) (FlagsEqOn.of_eq lf (by rw [hs]))
    | blsmskR dst src =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.blsmskR dst src) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.blsmskR dst src) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [hs]) (FlagsEqOn.of_eq lf (by rw [hs]))
    | bzhiRR dst a b =>
        have ha : s1.regs a = s2.regs a :=
          reg_eq_of_uses (.bzhiRR dst a b) hNoF1 hObs a (by simp [instUses])
        have hb : s1.regs b = s2.regs b :=
          reg_eq_of_uses (.bzhiRR dst a b) hNoF1 hObs b (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setRegFlags_step (.bzhiRR dst a b) dst _ _ _ _ hNoF1 rfl hObs
          (by rw [ha, hb]) (FlagsEqOn.of_eq lf (by rw [ha, hb]))
    | rorxRI dst src imm =>
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.rorxRI dst src imm) hNoF1 hObs src (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.rorxRI dst src imm) dst _ _ hNoF1 rfl rfl hObs
          (by rw [hs])
    | cmpRR a b =>
        have ha : s1.regs a = s2.regs a :=
          reg_eq_of_uses (.cmpRR a b) hNoF1 hObs a (by simp [instUses])
        have hb : s1.regs b = s2.regs b :=
          reg_eq_of_uses (.cmpRR a b) hNoF1 hObs b (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setFlags_step (.cmpRR a b) _ _ hNoF1 rfl hObs
          (FlagsEqOn.of_eq lf (by rw [ha, hb]))
    | cmpRI a imm =>
        have ha : s1.regs a = s2.regs a :=
          reg_eq_of_uses (.cmpRI a imm) hNoF1 hObs a (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setFlags_step (.cmpRI a imm) _ _ hNoF1 rfl hObs
          (FlagsEqOn.of_eq lf (by rw [ha]))
    | testRR a b =>
        have ha : s1.regs a = s2.regs a :=
          reg_eq_of_uses (.testRR a b) hNoF1 hObs a (by simp [instUses])
        have hb : s1.regs b = s2.regs b :=
          reg_eq_of_uses (.testRR a b) hNoF1 hObs b (by simp [instUses])
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setFlags_step (.testRR a b) _ _ hNoF1 rfl hObs
          (FlagsEqOn.of_eq lf (by rw [ha, hb]))
    | cmovCC cc dst src =>
        have hcc : evalCC cc s1.eflags = evalCC cc s2.eflags := by
          apply evalCC_eq_of_flagsEqOn
          exact flagsEqOn_reads_of_before (.cmovCC cc dst src) lf hBody.2.1
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.cmovCC cc dst src) hNoF1 hObs src (by simp [instUses])
        have hfl : FlagsEqOn lf s1.eflags s2.eflags := by
          have hd := flagsEqOn_diff_of_before (.cmovCC cc dst src) lf hBody.2.1
          simp only [instKillsFlags, FlagMask.diff, FlagMask.none, Bool.not_false, Bool.and_true] at hd
          exact hd
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false, hcc]
        split
        · refine ⟨hObs.1, fun _ => ⟨?_, hfl, hBody.2.2.1, hBody.2.2.2.1, ?_⟩⟩
          · intro r hlr
            simp only [MachState.setReg]
            by_cases hrd : r = dst
            · simp [hrd, hs]
            · simp [hrd]
              exact reg_eq_of_live_no_def (.cmovCC cc dst src) rfl hNoF1 hObs r hlr
          · intro r hns
            simp only [MachState.setReg]
            by_cases hrd : r = dst
            · simp [hrd, hs]
            · simp [hrd]
              exact hBody.2.2.2.2 r hns
        · refine ⟨hObs.1, fun _ => ⟨?_, hfl, hBody.2.2.1, hBody.2.2.2.1, hBody.2.2.2.2⟩⟩
          intro r hlr
          exact reg_eq_of_live_no_def (.cmovCC cc dst src) rfl hNoF1 hObs r hlr
    | setCC cc dst =>
        have hcc : evalCC cc s1.eflags = evalCC cc s2.eflags := by
          apply evalCC_eq_of_flagsEqOn
          exact flagsEqOn_reads_of_before (.setCC cc dst) lf hBody.2.1
        have hd : s1.regs dst = s2.regs dst :=
          reg_eq_of_uses (.setCC cc dst) hNoF1 hObs dst (by simp [instUses])
        have hfl : FlagsEqOn lf s1.eflags s2.eflags := by
          have hdf := flagsEqOn_diff_of_before (.setCC cc dst) lf hBody.2.1
          simp only [instKillsFlags, FlagMask.diff, FlagMask.none, Bool.not_false, Bool.and_true] at hdf
          exact hdf
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false, hcc, hd]
        refine ⟨hObs.1, fun _ => ⟨?_, hfl, hBody.2.2.1, hBody.2.2.2.1, ?_⟩⟩
        · intro r hlr
          simp only [MachState.setReg]
          by_cases hrd : r = dst
          · simp [hrd]
          · simp [hrd]
            exact reg_eq_of_live_no_def (.setCC cc dst) rfl hNoF1 hObs r hlr
        · intro r hns
          simp only [MachState.setReg]
          by_cases hrd : r = dst
          · simp [hrd]
          · simp [hrd]
            exact hBody.2.2.2.2 r hns
    | loadPayload dst ptrReg =>
        have hp : s1.regs ptrReg = s2.regs ptrReg :=
          reg_eq_of_uses (.loadPayload dst ptrReg) hNoF1 hObs ptrReg (by simp [instUses])
        have hh : s1.heap = s2.heap := hBody.2.2.2.1
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false, hp, hh]
        cases hlook : s2.heap (s2.regs ptrReg) with
        | none =>
            exact ⟨rfl, fun h => by cases h⟩
        | some obj =>
            by_cases hok : (obj.live && decide (obj.refcount ≥ 1)) = true
            · simp only [hok, ite_true]
              exact machObsEq_setReg_step (.loadPayload dst ptrReg) dst _ _ hNoF1 rfl rfl hObs rfl
            · simp only [hok]
              exact ⟨rfl, fun h => by cases h⟩
    | loadMem dst base disp =>
        have hb : s1.regs base = s2.regs base :=
          reg_eq_of_uses (.loadMem dst base disp) hNoF1 hObs base (by simp [instUses])
        have hm : s1.mem = s2.mem := hBody.2.2.1
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        exact machObsEq_setReg_step (.loadMem dst base disp) dst _ _ hNoF1 rfl rfl hObs
          (by rw [hb, hm])
    | storeMem base disp src =>
        have hb : s1.regs base = s2.regs base :=
          reg_eq_of_uses (.storeMem base disp src) hNoF1 hObs base (by simp [instUses])
        have hs : s1.regs src = s2.regs src :=
          reg_eq_of_uses (.storeMem base disp src) hNoF1 hObs src (by simp [instUses])
        have hm : s1.mem = s2.mem := hBody.2.2.1
        have hfl : FlagsEqOn lf s1.eflags s2.eflags := by
          have hd := flagsEqOn_diff_of_before (.storeMem base disp src) lf hBody.2.1
          simp only [instKillsFlags, FlagMask.diff, FlagMask.none, Bool.not_false, Bool.and_true] at hd
          exact hd
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false, MachState.setMem, hb, hs, hm]
        refine ⟨rfl, fun _ => ⟨?_, hfl, rfl, hBody.2.2.2.1, hBody.2.2.2.2⟩⟩
        intro r hlr
        exact reg_eq_of_live_no_def (.storeMem base disp src) rfl hNoF1 hObs r hlr
    | nop =>
        have hfl : FlagsEqOn lf s1.eflags s2.eflags := by
          have hd := flagsEqOn_diff_of_before .nop lf hBody.2.1
          simp only [instKillsFlags, FlagMask.diff, FlagMask.none, Bool.not_false, Bool.and_true] at hd
          exact hd
        simp only [execInst, hNoF1, hNoF2, Bool.false_eq_true, ite_false]
        refine ⟨hObs.1, fun _ => ⟨?_, hfl, hBody.2.2.1, hBody.2.2.2.1, hBody.2.2.2.2⟩⟩
        intro r hlr
        exact reg_eq_of_live_no_def .nop rfl hNoF1 hObs r hlr

/-- Sequence Backward Liveness Soundness Theorem: induction over `seq : List MachInst`. -/
theorem execSeq_live_sound (seq : List MachInst) (lr : RegMask) (lf : FlagMask) (ty : RegTyping)
    {s1 s2 : MachState}
    (hObs : MachObsEq (liveRegsSeq seq lr) (liveFlagsSeq seq lf) ty s1 s2) :
    MachObsEq lr lf ty (execSeq s1 seq) (execSeq s2 seq) := by
  induction seq generalizing s1 s2 with
  | nil => exact hObs
  | cons i is ih =>
      simp only [execSeq_cons]
      apply ih
      exact execInst_live_sound i (liveRegsSeq is lr) (liveFlagsSeq is lf) ty hObs

/-- Contextual Congruence Theorem for `x64_superopt_mach.zed`:
    replacing `ruleSrc rule` by `ruleDst rule` inside any straight-line context
    `pre ++ _ ++ post` preserves `MachObsEq lrOut lfOut ty` whenever `ruleGuard` holds
    against the backward-computed live EFLAGS of `post`! -/
theorem mach_rewrite_context_congruence
    (cfg : SuperoptConfig) (lrOut : RegMask) (lfOut : FlagMask) (ty : RegTyping)
    (pre post : List MachInst) (rule : MachRewriteRule) (s : MachState)
    (hGuard : ruleGuard cfg (liveFlagsSeq post lfOut) ty rule = true) :
    MachObsEq lrOut lfOut ty
      (execSeq s (pre ++ ruleSrc rule ++ post))
      (execSeq s (pre ++ ruleDst rule ++ post)) := by
  rw [List.append_assoc, List.append_assoc,
      execSeq_append, execSeq_append, execSeq_append, execSeq_append]
  apply execSeq_live_sound post lrOut lfOut ty
  exact machRewriteRule_sound cfg (liveRegsSeq post lrOut) (liveFlagsSeq post lfOut) ty
    rule (execSeq s pre) hGuard

/-- Single contextual rewrite step `(pre, rule, post)` representing one superopt rewrite site. -/
structure RewriteStep where
  pre  : List MachInst
  rule : MachRewriteRule
  post : List MachInst
  deriving DecidableEq, Repr

/-- Check whether `prog` matches `step.pre ++ ruleSrc step.rule ++ step.post` and passes `ruleGuard`. -/
def applyRewriteStep (cfg : SuperoptConfig) (lfOut : FlagMask) (ty : RegTyping)
    (prog : List MachInst) (step : RewriteStep) : List MachInst :=
  if prog == step.pre ++ ruleSrc step.rule ++ step.post &&
     ruleGuard cfg (liveFlagsSeq step.post lfOut) ty step.rule then
    step.pre ++ ruleDst step.rule ++ step.post
  else
    prog

/-- Single-step driver soundness theorem. -/
theorem applyRewriteStep_sound (cfg : SuperoptConfig) (lrOut : RegMask) (lfOut : FlagMask)
    (ty : RegTyping) (prog : List MachInst) (step : RewriteStep) (s : MachState) :
    MachObsEq lrOut lfOut ty
      (execSeq s prog)
      (execSeq s (applyRewriteStep cfg lfOut ty prog step)) := by
  unfold applyRewriteStep
  cases hCond : (prog == step.pre ++ ruleSrc step.rule ++ step.post &&
      ruleGuard cfg (liveFlagsSeq step.post lfOut) ty step.rule)
  · simp only [Bool.false_eq_true, ite_false]
    exact MachObsEq.refl _ _ _ _
  · simp only [ite_true]
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
    rcases hCond with ⟨hEq, hG⟩
    subst hEq
    exact mach_rewrite_context_congruence cfg lrOut lfOut ty step.pre step.post step.rule s hG

/-- Multi-step machine superoptimizer pass driver executing a list of verified rewrite steps. -/
def runSuperoptMachPass (cfg : SuperoptConfig) (lfOut : FlagMask) (ty : RegTyping)
    (prog : List MachInst) : List RewriteStep → List MachInst
  | []      => prog
  | st :: rest => runSuperoptMachPass cfg lfOut ty (applyRewriteStep cfg lfOut ty prog st) rest

/-- Master End-to-End Pass Soundness Theorem (`x64_superopt_mach.zed`):
    any multi-step superoptimizer pass preserves:
      1. exact live register values (`lrOut`),
      2. exact live `EFLAGS` (`lfOut`),
      3. exact memory & Perceus RC heap,
      4. every tagged-union tag/payload register, RC pointer, and frame pointer, and
      5. `TaggedUnionPtrValid ty`! -/
theorem runSuperoptMachPass_sound (cfg : SuperoptConfig) (lrOut : RegMask) (lfOut : FlagMask)
    (ty : RegTyping) (prog : List MachInst) (steps : List RewriteStep) (s : MachState) :
    MachObsEq lrOut lfOut ty
      (execSeq s prog)
      (execSeq s (runSuperoptMachPass cfg lfOut ty prog steps)) := by
  induction steps generalizing prog with
  | nil => exact MachObsEq.refl _ _ _ _
  | cons st rest ih =>
      simp only [runSuperoptMachPass]
      exact MachObsEq.trans
        (applyRewriteStep_sound cfg lrOut lfOut ty prog st s)
        (ih (applyRewriteStep cfg lfOut ty prog st))

/-- End-to-End Tagged-Union Unwrap Safety Theorem:
    Suppose `(rTag, rPay)` is a valid `#singleNonAtom` tagged-union pair in `s` with `s.fault = false`
    and `s.regs rTag = 0#64` (selecting the RC heap payload pointer).
    Rewriting `[cmpRI rTag 0#64] ++ [movRI64 rScratch 0#64] ++ [loadPayload rDst rPay]`
    into `[testRR rTag rTag] ++ [xor32Self rScratch] ++ [loadPayload rDst rPay]` (when `rScratch`
    and `rDst` are scalar) preserves `rPay`, never faults on `loadPayload`, and loads the exact
    same `obj.payloadData`! -/
theorem tagged_union_unwrap_after_superopt_safe
    (ty : RegTyping) (s : MachState) (rTag rPay rScratch rDst : Reg) (k : Nat)
    (hNoF : s.fault = false)
    (hValid : TaggedUnionPtrValid ty s.regs s.heap)
    (hTyPay : ty rPay = .unionPayload .singleNonAtom rTag (.rcHeapPtr k))
    (hTagZero : s.regs rTag = 0#64)
    (hScScratch : regIsScalar ty rScratch = true)
    (hScDst : regIsScalar ty rDst = true) :
    let origProg : List MachInst :=
      [.cmpRI rTag 0#64, .movRI64 rScratch 0#64, .loadPayload rDst rPay]
    let optProg  : List MachInst :=
      [.testRR rTag rTag, .xor32Self rScratch, .loadPayload rDst rPay]
    ∃ obj, s.heap (s.regs rPay) = some obj ∧
      (execSeq s optProg).fault = false ∧
      (execSeq s optProg).regs rDst = obj.payloadData ∧
      (execSeq s optProg).regs rDst = (execSeq s origProg).regs rDst ∧
      (execSeq s optProg).regs rPay = s.regs rPay := by
  intro origProg optProg
  have hPayNeScratch : rPay ≠ rScratch := by
    intro hEq
    subst hEq
    simp [regIsScalar, hTyPay] at hScScratch
  have hPayNeDst : rPay ≠ rDst := by
    intro hEq
    subst hEq
    simp [regIsScalar, hTyPay] at hScDst
  rcases hValid.2.1 rPay .singleNonAtom rTag k hTyPay with ⟨_, _, hPtr⟩
  have hSel : tagSelectsPtr .singleNonAtom (s.regs rTag) = true := by
    simp [tagSelectsPtr, hTagZero]
  rcases hPtr hSel with ⟨_, obj, hHeap, hLive, hRc, _⟩
  refine ⟨obj, hHeap, ?_, ?_, ?_, ?_⟩
  · simp [optProg, execSeq, execInst, hNoF, MachState.setFlags, MachState.setRegFlags,
      MachState.setReg, hPayNeScratch, hHeap, hLive, hRc]
  · simp [optProg, execSeq, execInst, hNoF, MachState.setFlags, MachState.setRegFlags,
      MachState.setReg, hPayNeScratch, hHeap, hLive, hRc]
  · simp [optProg, origProg, execSeq, execInst, hNoF, MachState.setFlags, MachState.setRegFlags,
      MachState.setReg, hPayNeScratch, hHeap, hLive, hRc]
  · simp [optProg, execSeq, execInst, hNoF, MachState.setFlags, MachState.setRegFlags,
      MachState.setReg, hPayNeScratch, hPayNeDst, hHeap, hLive, hRc]

/-! ============================================================================
    Part 6: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
            Proving Strict Necessity of Every Precondition & Guard
    ============================================================================ -/

/-- Default all-scalar register typing for counterexamples. -/
def allScalarTyping : RegTyping := fun _ => .scalar

/-- Counterexample helper: construct a non-faulting machine state with custom regs, flags, heap. -/
def mkState (regs : Reg → Word64) (ef : EFlags) (heap : Heap) : MachState :=
  { regs := regs, eflags := ef, mem := fun _ => 0#64, heap := heap, fault := false }

/-- Negative Control 1: `movZeroToXor32` (`mov r, 0 ~> xor32 r, r`) is UNSOUND when `ZF` or `CF`
    is live (`mov` preserves `EFlags`, while `xor32` sets `ZF=true, CF=false`). -/
theorem neg_ctrl_xor32_clobbers_live_eflags :
    ¬ (∀ s : MachState,
        MachObsEq RegMask.all FlagMask.all allScalarTyping
          (execSeq s (ruleSrc (.movZeroToXor32 RAX)))
          (execSeq s (ruleDst (.movZeroToXor32 RAX)))) := by
  intro hAll
  let s0 : MachState := mkState (fun _ => 7#64) ⟨false, false, false, true, false⟩ (fun _ => none)
  have h := (hAll s0).2 rfl
  have hzf := h.2.1.1 rfl
  simp [ruleSrc, ruleDst, execSeq, execInst, s0, mkState, MachState.setReg,
    MachState.setRegFlags, logicFlags32] at hzf

/-- Negative Control 2: `leaAdd2` (`mov dst, a; add dst, b ~> lea dst, [a + b]`) is UNSOUND
    when `EFLAGS` (`ZF`/`CF`) is live (`add` sets `ZF=true, CF=true` on `(-1) + 1`, while `lea`
    leaves `EFLAGS` untouched). -/
theorem neg_ctrl_lea_add2_clobbers_live_eflags :
    ¬ (∀ s : MachState,
        MachObsEq RegMask.all FlagMask.zfOnly allScalarTyping
          (execSeq s (ruleSrc (.leaAdd2 RAX RDI RSI)))
          (execSeq s (ruleDst (.leaAdd2 RAX RDI RSI)))) := by
  intro hAll
  let regs0 : Reg → Word64 := fun r =>
    if r = RDI then BitVec.ofNat 64 (2 ^ 64 - 1)
    else if r = RSI then 1#64
    else 0#64
  let s0 : MachState := mkState regs0 EFlags.zero (fun _ => none)
  have h := (hAll s0).2 rfl
  have hzf := h.2.1.1 rfl
  simp [ruleSrc, ruleDst, execSeq, execInst, s0, mkState, regs0, RDI, RSI, RAX,
    MachState.setReg, MachState.setRegFlags, addFlags64, EFlags.zero] at hzf

/-- Negative Control 3: Applying 32-bit zero-extending `and32RI` to a live 64-bit tagged-union
    payload pointer (`0x0000_7FFF_0000_1000`) truncates its upper 32 bits, DESTROYING
    `TaggedUnionPtrValid` and causing a subsequent `loadPayload` to FAULT (`fault = true`)! -/
theorem neg_ctrl_and32_truncates_tagged_union_payload_ptr :
    let highPtr : Word64 := BitVec.ofNat 64 0x00007FFF00001000
    let obj : HeapObj := ⟨1, true, 1, 0xCAFEBABE#64⟩
    let heap0 : Heap := fun a => if a = highPtr then some obj else none
    let ty : RegTyping := fun r =>
      if r = RDI then .unionTag .singleNonAtom RSI
      else if r = RSI then .unionPayload .singleNonAtom RDI (.rcHeapPtr 1)
      else .scalar
    let regs0 : Reg → Word64 := fun r =>
      if r = RDI then 0#64
      else if r = RSI then highPtr
      else 0#64
    let s0 : MachState := mkState regs0 EFlags.zero heap0
    TaggedUnionPtrValid ty s0.regs s0.heap ∧
    ¬ TaggedUnionPtrValid ty (execInst s0 (.and32RI RSI 0xFFFFFFFF#32)).regs
        (execInst s0 (.and32RI RSI 0xFFFFFFFF#32)).heap ∧
    (execSeq s0 [.and32RI RSI 0xFFFFFFFF#32, .loadPayload RAX RSI]).fault = true := by
  intro highPtr obj heap0 ty regs0 s0
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro r k htr
      simp only [ty] at htr
      split at htr
      · cases htr
      · split at htr <;> cases htr
    · intro rPay dom rTag k htPay
      simp only [ty] at htPay
      split at htPay
      · cases htPay
      · split at htPay
        · rename_i hEq
          subst hEq
          cases htPay
          refine ⟨by decide, by simp [ty, RDI, RSI], ?_⟩
          intro _
          refine ⟨by decide, obj, ?_, rfl, Nat.le_refl 1, rfl⟩
          simp [s0, mkState, regs0, heap0, RDI, RSI]
        · cases htPay
    · intro rPay dom rTag fields htPay
      simp only [ty] at htPay
      split at htPay
      · cases htPay
      · split at htPay <;> cases htPay
  · intro hBad
    have htPay : ty RSI = .unionPayload .singleNonAtom RDI (.rcHeapPtr 1) := by
      simp [ty, RDI, RSI]
    rcases hBad.2.1 RSI .singleNonAtom RDI 1 htPay with ⟨_, _, hPtr⟩
    have hSel : tagSelectsPtr .singleNonAtom
        ((execInst s0 (.and32RI RSI 0xFFFFFFFF#32)).regs RDI) = true := by
      decide
    rcases hPtr hSel with ⟨_, o', hLook, _, _, _⟩
    have hNone : (execInst s0 (.and32RI RSI 0xFFFFFFFF#32)).heap
        ((execInst s0 (.and32RI RSI 0xFFFFFFFF#32)).regs RSI) = none := by
      decide
    rw [hNone] at hLook
    cases hLook
  · decide

/-- Negative Control 4: `and64ToAnd32` (`and r, 0x80000000 ~> and32 r, 0x80000000`) is UNSOUND
    when `SF` is live (`and64` yields `SF = false` since bit 63 is 0, while `and32` yields
    `SF = true` since bit 31 is 1)! -/
theorem neg_ctrl_and64_to_and32_clobbers_live_sf :
    ¬ (∀ s : MachState,
        MachObsEq RegMask.all FlagMask.all allScalarTyping
          (execSeq s (ruleSrc (.and64ToAnd32 RAX 0x80000000#64)))
          (execSeq s (ruleDst (.and64ToAnd32 RAX 0x80000000#64)))) := by
  intro hAll
  let s0 : MachState := mkState (fun _ => 0x80000000#64) EFlags.zero (fun _ => none)
  have h := (hAll s0).2 rfl
  have hsf := h.2.1.2.1 rfl
  revert hsf
  decide

/-- Negative Control 5: Clobbering a live `unionTag` register (turning atom tag `0x1234` into
    `0#64` via `xor32Self` while `payloadReg` holds non-heap scalar `42#64`) DESTROYS
    `TaggedUnionPtrValid` and causes `loadPayload` to FAULT! -/
theorem neg_ctrl_clobber_union_tag_breaks_tagged_union_valid :
    let ty : RegTyping := fun r =>
      if r = RDI then .unionTag .singleNonAtom RSI
      else if r = RSI then .unionPayload .singleNonAtom RDI (.rcHeapPtr 1)
      else .scalar
    let regs0 : Reg → Word64 := fun r =>
      if r = RDI then 0x1234#64
      else if r = RSI then 42#64
      else 0#64
    let s0 : MachState := mkState regs0 EFlags.zero (fun _ => none)
    TaggedUnionPtrValid ty s0.regs s0.heap ∧
    ¬ TaggedUnionPtrValid ty (execInst s0 (.xor32Self RDI)).regs
        (execInst s0 (.xor32Self RDI)).heap ∧
    (execSeq s0 [.xor32Self RDI, .loadPayload RAX RSI]).fault = true := by
  intro ty regs0 s0
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro r k htr
      simp only [ty] at htr
      split at htr
      · cases htr
      · split at htr <;> cases htr
    · intro rPay dom rTag k htPay
      simp only [ty] at htPay
      split at htPay
      · cases htPay
      · split at htPay
        · rename_i hEq
          subst hEq
          cases htPay
          refine ⟨by decide, by simp [ty, RDI, RSI], ?_⟩
          intro hSel
          simp [s0, mkState, regs0, tagSelectsPtr, RDI] at hSel
        · cases htPay
    · intro rPay dom rTag fields htPay
      simp only [ty] at htPay
      split at htPay
      · cases htPay
      · split at htPay <;> cases htPay
  · intro hBad
    have htPay : ty RSI = .unionPayload .singleNonAtom RDI (.rcHeapPtr 1) := by
      simp [ty, RDI, RSI]
    rcases hBad.2.1 RSI .singleNonAtom RDI 1 htPay with ⟨_, _, hPtr⟩
    have hSel : tagSelectsPtr .singleNonAtom ((execInst s0 (.xor32Self RDI)).regs RDI) = true := by
      decide
    rcases hPtr hSel with ⟨_, o', hLook, _, _, _⟩
    simp [execInst, s0, mkState, MachState.setRegFlags] at hLook
  · decide

/-- Negative Control 6: `leaAdd2` is UNSOUND when `dst = b` (`mov b, a; add b, b` computes
    `a + a = 2a`, while `lea b, [a + b]` computes `a + b_old`). -/
theorem neg_ctrl_lea_add2_dst_aliases_b_wrong_result :
    ¬ (∀ s : MachState,
        MachObsEq RegMask.all FlagMask.none allScalarTyping
          (execSeq s (ruleSrc (.leaAdd2 RSI RDI RSI)))
          (execSeq s (ruleDst (.leaAdd2 RSI RDI RSI)))) := by
  intro hAll
  let regs0 : Reg → Word64 := fun r =>
    if r = RDI then 10#64
    else if r = RSI then 3#64
    else 0#64
  let s0 : MachState := mkState regs0 EFlags.zero (fun _ => none)
  have h := (hAll s0).2 rfl
  have hrsi := h.1 RSI rfl
  revert hrsi
  decide

/-- Negative Control 7: `rorToRorx` (`mov dst, src; ror dst, 1 ~> rorx dst, src, 1`) is UNSOUND
    when `CF` is live (`ror` updates `CF` from bit 0 / new MSB, while `rorx` is flag-neutral). -/
theorem neg_ctrl_ror_to_rorx_clobbers_live_cf :
    ¬ (∀ s : MachState,
        MachObsEq RegMask.all FlagMask.all allScalarTyping
          (execSeq s (ruleSrc (.rorToRorx RAX RDI 1)))
          (execSeq s (ruleDst (.rorToRorx RAX RDI 1)))) := by
  intro hAll
  let s0 : MachState := mkState (fun _ => 1#64) EFlags.zero (fun _ => none)
  have h := (hAll s0).2 rfl
  have hcf := h.2.1.2.2.2.1 rfl
  revert hcf
  decide

/-- Negative Control 8: `addZeroElim` (`add r, 0 ~> []`) is UNSOUND when `ZF` is live
    (`add r, 0` sets `ZF = true` on `r = 0`, while `[]` preserves initial `ZF = false`). -/
theorem neg_ctrl_add_zero_elim_breaks_live_zf :
    ¬ (∀ s : MachState,
        MachObsEq RegMask.all FlagMask.zfOnly allScalarTyping
          (execSeq s (ruleSrc (.addZeroElim RAX)))
          (execSeq s (ruleDst (.addZeroElim RAX)))) := by
  intro hAll
  let s0 : MachState := mkState (fun _ => 0#64) EFlags.zero (fun _ => none)
  have h := (hAll s0).2 rfl
  have hzf := h.2.1.1 rfl
  revert hzf
  decide

/-- Negative Control 9: `ruleGuard` rejects `RSP` as SIB index, rejects 32-bit/LEA rewrites
    targeting a tagged-union payload pointer, rejects `and64ToAnd32` when `SF` is live, and
    rejects `LEA` rewrites under `@cryptosafe`. -/
theorem neg_ctrl_guards_reject_unsafe_rewrites :
    let cfgNorm   : SuperoptConfig := ⟨true, true, false⟩
    let cfgCrypto : SuperoptConfig := ⟨true, true, true⟩
    let tyUnion   : RegTyping := fun r =>
      if r = RDI then .unionTag .singleNonAtom RSI
      else if r = RSI then .unionPayload .singleNonAtom RDI (.rcHeapPtr 1)
      else .scalar
    ruleGuard cfgNorm FlagMask.none allScalarTyping (.leaAdd2 RAX RDI RSP) = false ∧
    ruleGuard cfgNorm FlagMask.none tyUnion (.and64ToAnd32 RSI 0xFFFF#64) = false ∧
    ruleGuard cfgNorm FlagMask.none tyUnion (.movZeroToXor32 RDI) = false ∧
    ruleGuard cfgNorm FlagMask.all allScalarTyping (.and64ToAnd32 RAX 0x80000000#64) = false ∧
    ruleGuard cfgCrypto FlagMask.none allScalarTyping (.leaMul3 RAX RDI) = false := by
  decide

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`decide`) &
            Zero-Trust Kernel Audits (`#guard_msgs`)
    ============================================================================ -/

/-- Witness 7.1: 1-step and 2-step `LEA` / `LEA; SHL` constant-multiply rewrites match exact
    64-bit `imul` on boundary values (`0, 1, -1, INT64_MIN, INT64_MAX`) for `*3, *5, *9, *15, *36`. -/
theorem witness_lea_mul_const_boundaries :
    let vals : List Word64 :=
      [0#64, 1#64, BitVec.ofNat 64 (2 ^ 64 - 1), BitVec.ofNat 64 (2 ^ 63),
       BitVec.ofNat 64 (2 ^ 63 - 1)]
    vals.all (fun x =>
      decide (x + x * 2#64 = x * 3#64) &&
      decide (x + x * 4#64 = x * 5#64) &&
      decide (x + x * 8#64 = x * 9#64) &&
      decide (let y := x + x * 2#64; y + y * 4#64 = x * 15#64) &&
      decide (let y := x + x * 8#64; y <<< 2 = x * 36#64)) = true := by
  decide

/-- Witness 7.2: `cmp r, 0 ~> test r, r` preserves all 5 `EFLAGS` on boundary 64-bit values
    and matches `#singleNonAtom` `tagSelectsPtr`. -/
theorem witness_cmp_zero_test_tagged_union :
    let vals : List Word64 :=
      [0#64, 1#64, 0x1234#64, BitVec.ofNat 64 (2 ^ 64 - 1), BitVec.ofNat 64 (2 ^ 63)]
    vals.all (fun x =>
      decide (subFlags64 x 0#64 = logicFlags64 (x &&& x)) &&
      decide (tagSelectsPtr .singleNonAtom x = (logicFlags64 (x &&& x)).zf)) = true := by
  decide

/-- Witness 7.3: End-to-end `runSuperoptMachPass` optimizes a tagged-union tag check + scalar
    `lea` + `loadPayload` sequence while preserving exact result, `EFLAGS`, and the 64-bit
    high-address tagged-union payload pointer (`0x0000_7FFF_0000_1000`). -/
theorem witness_end_to_end_superopt_tagged_union_pass :
    let cfg : SuperoptConfig := ⟨true, true, false⟩
    let highPtr : Word64 := BitVec.ofNat 64 0x00007FFF00001000
    let obj : HeapObj := ⟨1, true, 1, 0xDEADBEEF#64⟩
    let heap0 : Heap := fun a => if a = highPtr then some obj else none
    let ty : RegTyping := fun r =>
      if r = RDI then .unionTag .singleNonAtom RSI
      else if r = RSI then .unionPayload .singleNonAtom RDI (.rcHeapPtr 1)
      else .scalar
    let regs0 : Reg → Word64 := fun r =>
      if r = RDI then 0#64
      else if r = RSI then highPtr
      else if r = R8 then 10#64
      else if r = R9 then 20#64
      else 0#64
    let s0 : MachState := mkState regs0 EFlags.zero heap0
    let orig : List MachInst :=
      [.movRR R10 R8, .addRR R10 R9, .cmpRI RDI 0#64, .loadPayload RAX RSI]
    let step1 : RewriteStep := ⟨[], .leaAdd2 R10 R8 R9, [.cmpRI RDI 0#64, .loadPayload RAX RSI]⟩
    let step2 : RewriteStep := ⟨[.leaSib R10 R8 R9 ⟨0, by decide⟩ 0#64], .cmpZeroToTest RDI,
      [.loadPayload RAX RSI]⟩
    let opt := runSuperoptMachPass cfg FlagMask.zfOnly ty orig [step1, step2]
    let sOrig := execSeq s0 orig
    let sOpt  := execSeq s0 opt
    sOpt.fault = false ∧
    sOpt.regs RAX = 0xDEADBEEF#64 ∧
    sOpt.regs RAX = sOrig.regs RAX ∧
    sOpt.regs R10 = 30#64 ∧
    sOpt.regs R10 = sOrig.regs R10 ∧
    sOpt.regs RSI = highPtr ∧
    sOpt.eflags.zf = true ∧
    sOpt.eflags.zf = sOrig.eflags.zf := by
  decide

end ZedVerify.X64SuperoptMachRewriteSound

-- Zero-Trust Kernel Audits (`#guard_msgs` verifies only standard Lean core axioms)

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.machRewriteRule_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.machRewriteRule_sound

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.machRewriteRule_preserves_taggedUnionPtrValid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.machRewriteRule_preserves_taggedUnionPtrValid

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.execSeq_live_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.execSeq_live_sound

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.mach_rewrite_context_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.mach_rewrite_context_congruence

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.runSuperoptMachPass_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.runSuperoptMachPass_sound

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.tagged_union_unwrap_after_superopt_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.tagged_union_unwrap_after_superopt_safe

/--
info: 'ZedVerify.X64SuperoptMachRewriteSound.neg_ctrl_and32_truncates_tagged_union_payload_ptr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.X64SuperoptMachRewriteSound.neg_ctrl_and32_truncates_tagged_union_payload_ptr
