/-
  Zero-Trust Lean 4 Formal Verification (`w98_lean_04_zabi_type_hash_inj`)
  Repository: ZedPL/zedc
  Module: verify/lean/zabi_type_hash_inj_proof.lean

  Canonical ZABI v1 signature validation soundness and encoding injectivity:
    1. Prefix-free, injective canonical serialization of `ZabiType`, `CanonicalTypeSig`,
       and full `ZabiSignature` (covering ZABI version, Perceus header layout, borrow mask,
       `@cryptosafe` timing bit, and canonical structural type signature).
    2. Hash-digest injectivity under any collision-free cryptographic hash oracle (SHA-256 / BLAKE3).
    3. Fail-closed validation soundness: any mismatch in ZABI version, Perceus header layout,
       borrow mask, cryptosafe bit, or canonical type signature is rejected fail-closed with
       `#abiMismatch` (`ValidationError.abiMismatch`) before `.zed_got` slot publication.
    4. Multi-step `.zed_got` slot publication trace invariant: no mismatched signature can ever
       be published into any GOT slot, and rejected attempts leave table state unchanged.
    5. Concrete negative-control counterexamples for every mismatch axis plus positive witnesses
       and zero-trust `#guard_msgs in #print axioms` audits.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/zabi_type_hash_inj_proof.lean
-/

namespace ZedVerify.ZabiTypeHashInj

/-! ## Part 1: ZABI v1 Constants, Perceus Layout, Types & Signatures -/

/-- Canonical ZABI v1 wire-format version (`ZABI_CANON_VERSION = 1`). -/
def ZABI_V1_VERSION : Nat := 1

/-- Perceus reference-counting object header layout across dynamic library boundaries. -/
structure PerceusHeaderLayout where
  layoutVersion : Nat
  rcOffset : Nat
  immortalSentinel : Int
  headerBytes : Nat
  deriving DecidableEq, Repr

/-- Canonical ZABI v1 Perceus header layout (`rc_layout_version = 1`, 16-byte header, `RC = -1` immortal). -/
def canonicalPerceusV1 : PerceusHeaderLayout :=
  { layoutVersion := 1
    rcOffset := 0
    immortalSentinel := -1
    headerBytes := 16 }

/-- Calling convention governing ZABI v1 register, stack, and FIP reuse-token layout. -/
inductive CallConv where
  | zedFast
  | zedFip
  | cAbi
  deriving DecidableEq, Repr

/-- Structural type AST in ZABI v1 (matching `zed/lib/dynlib/zabi_type_hash_canon.zed`). -/
inductive ZabiType where
  | unit
  | bool
  | i64
  | f64
  | utf8String
  | bytes
  | refinedInt (hasLo : Bool) (lo : Int) (hasHi : Bool) (hi : Int)
  | array (elem : ZabiType)
  | tuple (elems : List ZabiType)
  | structTy (name : String) (fields : List (String × ZabiType))
  | unionTy (variants : List ZabiType)
  | opaqueHandle (name : String)

/-- Canonical structural callable type signature (parameter types, return type, effects, calling convention). -/
structure CanonicalTypeSig where
  callConv : CallConv
  params : List ZabiType
  retType : ZabiType
  effects : List String
  isOpenEffect : Bool
  fipReuseTokens : Nat

/-- Complete ZABI v1 exported/expected symbol ABI signature validated before slot publication. -/
structure ZabiSignature where
  zabiVersion : Nat
  perceusLayout : PerceusHeaderLayout
  borrowMask : Nat
  cryptosafeBit : Bool
  typeSig : CanonicalTypeSig

/-! ## Part 2: Self-Delimiting Canonical Token Stream & Injectivity Proofs -/

/-- Canonical wire-format tokens forming a self-delimiting serialization of ZABI v1 signatures. -/
inductive CanonToken where
  | domSig
  | domType
  | natVal (n : Nat)
  | intVal (z : Int)
  | boolVal (b : Bool)
  | strVal (s : String)
  | ccTag (cc : CallConv)
  | tyUnit
  | tyBool
  | tyI64
  | tyF64
  | tyUtf8String
  | tyBytes
  | tyRefinedInt
  | tyArray
  | tyTuple
  | tyStruct
  | tyUnion
  | tyOpaqueHandle
  deriving DecidableEq, Repr

/-- Length-prefixed encoding of a list of strings. -/
def encodeStrListAux : List String → List CanonToken
  | [] => []
  | s :: rest => .strVal s :: encodeStrListAux rest

def encodeStrList (ss : List String) : List CanonToken :=
  .natVal ss.length :: encodeStrListAux ss

theorem encodeStrListAux_prefix_free :
    ∀ (xs ys : List String) (r1 r2 : List CanonToken),
      xs.length = ys.length →
      encodeStrListAux xs ++ r1 = encodeStrListAux ys ++ r2 →
      xs = ys ∧ r1 = r2
  | [], [], r1, r2, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, r1, r2, hlen, h => by
    simp only [encodeStrListAux, List.cons_append, List.cons.injEq, CanonToken.strVal.injEq] at h
    rcases h with ⟨hxy, htail⟩
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have ⟨hxs, hr⟩ := encodeStrListAux_prefix_free xs ys r1 r2 hlen' htail
    exact ⟨by rw [hxy, hxs], hr⟩

theorem encodeStrList_prefix_free (xs ys : List String) (r1 r2 : List CanonToken)
    (h : encodeStrList xs ++ r1 = encodeStrList ys ++ r2) :
    xs = ys ∧ r1 = r2 := by
  simp only [encodeStrList, List.cons_append, List.cons.injEq, CanonToken.natVal.injEq] at h
  exact encodeStrListAux_prefix_free xs ys r1 r2 h.1 h.2

mutual
  /-- Self-delimiting canonical serialization of a `ZabiType`. -/
  def encodeType : ZabiType → List CanonToken
    | .unit => [.tyUnit]
    | .bool => [.tyBool]
    | .i64 => [.tyI64]
    | .f64 => [.tyF64]
    | .utf8String => [.tyUtf8String]
    | .bytes => [.tyBytes]
    | .refinedInt hasLo lo hasHi hi =>
        [.tyRefinedInt, .boolVal hasLo, .intVal lo, .boolVal hasHi, .intVal hi]
    | .array elem => .tyArray :: encodeType elem
    | .tuple elems => .tyTuple :: .natVal elems.length :: encodeTypeList elems
    | .structTy name fields => .tyStruct :: .strVal name :: .natVal fields.length :: encodeFieldList fields
    | .unionTy variants => .tyUnion :: .natVal variants.length :: encodeTypeList variants
    | .opaqueHandle name => [.tyOpaqueHandle, .strVal name]

  /-- Concatenation of canonical encodings of a type list (length is prefixed by the caller). -/
  def encodeTypeList : List ZabiType → List CanonToken
    | [] => []
    | t :: ts => encodeType t ++ encodeTypeList ts

  /-- Concatenation of canonical encodings of named struct fields (length is prefixed by the caller). -/
  def encodeFieldList : List (String × ZabiType) → List CanonToken
    | [] => []
    | (fname, fty) :: fs => .strVal fname :: encodeType fty ++ encodeFieldList fs
end

mutual
  /-- Prefix-free property of `encodeType`: no canonical type encoding is a strict prefix of another. -/
  theorem encodeType_prefix_free :
      ∀ (t1 t2 : ZabiType) (r1 r2 : List CanonToken),
        encodeType t1 ++ r1 = encodeType t2 ++ r2 → t1 = t2 ∧ r1 = r2
    | .unit, .unit, r1, r2, h => by simp [encodeType] at h; exact ⟨rfl, h⟩
    | .bool, .bool, r1, r2, h => by simp [encodeType] at h; exact ⟨rfl, h⟩
    | .i64, .i64, r1, r2, h => by simp [encodeType] at h; exact ⟨rfl, h⟩
    | .f64, .f64, r1, r2, h => by simp [encodeType] at h; exact ⟨rfl, h⟩
    | .utf8String, .utf8String, r1, r2, h => by simp [encodeType] at h; exact ⟨rfl, h⟩
    | .bytes, .bytes, r1, r2, h => by simp [encodeType] at h; exact ⟨rfl, h⟩
    | .refinedInt hl1 l1 hh1 h1, .refinedInt hl2 l2 hh2 h2, r1, r2, h => by
        simp [encodeType] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, hr⟩
        exact ⟨rfl, hr⟩
    | .array e1, .array e2, r1, r2, h => by
        simp only [encodeType, List.cons_append, List.cons.injEq] at h
        have ⟨he, hr⟩ := encodeType_prefix_free e1 e2 r1 r2 h.2
        exact ⟨by rw [he], hr⟩
    | .tuple es1, .tuple es2, r1, r2, h => by
        simp only [encodeType, List.cons_append, List.cons.injEq, CanonToken.natVal.injEq] at h
        have ⟨hes, hr⟩ := encodeTypeList_prefix_free es1 es2 r1 r2 h.2.1 h.2.2
        exact ⟨by rw [hes], hr⟩
    | .structTy n1 fs1, .structTy n2 fs2, r1, r2, h => by
        simp only [encodeType, List.cons_append, List.cons.injEq,
          CanonToken.strVal.injEq, CanonToken.natVal.injEq] at h
        rcases h with ⟨_, hn, hlen, htail⟩
        have ⟨hfs, hr⟩ := encodeFieldList_prefix_free fs1 fs2 r1 r2 hlen htail
        exact ⟨by rw [hn, hfs], hr⟩
    | .unionTy vs1, .unionTy vs2, r1, r2, h => by
        simp only [encodeType, List.cons_append, List.cons.injEq, CanonToken.natVal.injEq] at h
        have ⟨hvs, hr⟩ := encodeTypeList_prefix_free vs1 vs2 r1 r2 h.2.1 h.2.2
        exact ⟨by rw [hvs], hr⟩
    | .opaqueHandle n1, .opaqueHandle n2, r1, r2, h => by
        simp [encodeType] at h
        rcases h with ⟨rfl, hr⟩
        exact ⟨rfl, hr⟩
    | .unit, .bool, _, _, h | .unit, .i64, _, _, h | .unit, .f64, _, _, h
    | .unit, .utf8String, _, _, h | .unit, .bytes, _, _, h | .unit, .refinedInt _ _ _ _, _, _, h
    | .unit, .array _, _, _, h | .unit, .tuple _, _, _, h | .unit, .structTy _ _, _, _, h
    | .unit, .unionTy _, _, _, h | .unit, .opaqueHandle _, _, _, h
    | .bool, .unit, _, _, h | .bool, .i64, _, _, h | .bool, .f64, _, _, h
    | .bool, .utf8String, _, _, h | .bool, .bytes, _, _, h | .bool, .refinedInt _ _ _ _, _, _, h
    | .bool, .array _, _, _, h | .bool, .tuple _, _, _, h | .bool, .structTy _ _, _, _, h
    | .bool, .unionTy _, _, _, h | .bool, .opaqueHandle _, _, _, h
    | .i64, .unit, _, _, h | .i64, .bool, _, _, h | .i64, .f64, _, _, h
    | .i64, .utf8String, _, _, h | .i64, .bytes, _, _, h | .i64, .refinedInt _ _ _ _, _, _, h
    | .i64, .array _, _, _, h | .i64, .tuple _, _, _, h | .i64, .structTy _ _, _, _, h
    | .i64, .unionTy _, _, _, h | .i64, .opaqueHandle _, _, _, h
    | .f64, .unit, _, _, h | .f64, .bool, _, _, h | .f64, .i64, _, _, h
    | .f64, .utf8String, _, _, h | .f64, .bytes, _, _, h | .f64, .refinedInt _ _ _ _, _, _, h
    | .f64, .array _, _, _, h | .f64, .tuple _, _, _, h | .f64, .structTy _ _, _, _, h
    | .f64, .unionTy _, _, _, h | .f64, .opaqueHandle _, _, _, h
    | .utf8String, .unit, _, _, h | .utf8String, .bool, _, _, h | .utf8String, .i64, _, _, h
    | .utf8String, .f64, _, _, h | .utf8String, .bytes, _, _, h | .utf8String, .refinedInt _ _ _ _, _, _, h
    | .utf8String, .array _, _, _, h | .utf8String, .tuple _, _, _, h | .utf8String, .structTy _ _, _, _, h
    | .utf8String, .unionTy _, _, _, h | .utf8String, .opaqueHandle _, _, _, h
    | .bytes, .unit, _, _, h | .bytes, .bool, _, _, h | .bytes, .i64, _, _, h
    | .bytes, .f64, _, _, h | .bytes, .utf8String, _, _, h | .bytes, .refinedInt _ _ _ _, _, _, h
    | .bytes, .array _, _, _, h | .bytes, .tuple _, _, _, h | .bytes, .structTy _ _, _, _, h
    | .bytes, .unionTy _, _, _, h | .bytes, .opaqueHandle _, _, _, h
    | .refinedInt _ _ _ _, .unit, _, _, h | .refinedInt _ _ _ _, .bool, _, _, h
    | .refinedInt _ _ _ _, .i64, _, _, h | .refinedInt _ _ _ _, .f64, _, _, h
    | .refinedInt _ _ _ _, .utf8String, _, _, h | .refinedInt _ _ _ _, .bytes, _, _, h
    | .refinedInt _ _ _ _, .array _, _, _, h | .refinedInt _ _ _ _, .tuple _, _, _, h
    | .refinedInt _ _ _ _, .structTy _ _, _, _, h | .refinedInt _ _ _ _, .unionTy _, _, _, h
    | .refinedInt _ _ _ _, .opaqueHandle _, _, _, h
    | .array _, .unit, _, _, h | .array _, .bool, _, _, h | .array _, .i64, _, _, h
    | .array _, .f64, _, _, h | .array _, .utf8String, _, _, h | .array _, .bytes, _, _, h
    | .array _, .refinedInt _ _ _ _, _, _, h | .array _, .tuple _, _, _, h
    | .array _, .structTy _ _, _, _, h | .array _, .unionTy _, _, _, h | .array _, .opaqueHandle _, _, _, h
    | .tuple _, .unit, _, _, h | .tuple _, .bool, _, _, h | .tuple _, .i64, _, _, h
    | .tuple _, .f64, _, _, h | .tuple _, .utf8String, _, _, h | .tuple _, .bytes, _, _, h
    | .tuple _, .refinedInt _ _ _ _, _, _, h | .tuple _, .array _, _, _, h
    | .tuple _, .structTy _ _, _, _, h | .tuple _, .unionTy _, _, _, h | .tuple _, .opaqueHandle _, _, _, h
    | .structTy _ _, .unit, _, _, h | .structTy _ _, .bool, _, _, h | .structTy _ _, .i64, _, _, h
    | .structTy _ _, .f64, _, _, h | .structTy _ _, .utf8String, _, _, h | .structTy _ _, .bytes, _, _, h
    | .structTy _ _, .refinedInt _ _ _ _, _, _, h | .structTy _ _, .array _, _, _, h
    | .structTy _ _, .tuple _, _, _, h | .structTy _ _, .unionTy _, _, _, h | .structTy _ _, .opaqueHandle _, _, _, h
    | .unionTy _, .unit, _, _, h | .unionTy _, .bool, _, _, h | .unionTy _, .i64, _, _, h
    | .unionTy _, .f64, _, _, h | .unionTy _, .utf8String, _, _, h | .unionTy _, .bytes, _, _, h
    | .unionTy _, .refinedInt _ _ _ _, _, _, h | .unionTy _, .array _, _, _, h
    | .unionTy _, .tuple _, _, _, h | .unionTy _, .structTy _ _, _, _, h | .unionTy _, .opaqueHandle _, _, _, h
    | .opaqueHandle _, .unit, _, _, h | .opaqueHandle _, .bool, _, _, h | .opaqueHandle _, .i64, _, _, h
    | .opaqueHandle _, .f64, _, _, h | .opaqueHandle _, .utf8String, _, _, h | .opaqueHandle _, .bytes, _, _, h
    | .opaqueHandle _, .refinedInt _ _ _ _, _, _, h | .opaqueHandle _, .array _, _, _, h
    | .opaqueHandle _, .tuple _, _, _, h | .opaqueHandle _, .structTy _ _, _, _, h | .opaqueHandle _, .unionTy _, _, _, h => by
        simp [encodeType] at h

  /-- Prefix-free property for equal-length type lists. -/
  theorem encodeTypeList_prefix_free :
      ∀ (ts1 ts2 : List ZabiType) (r1 r2 : List CanonToken),
        ts1.length = ts2.length →
        encodeTypeList ts1 ++ r1 = encodeTypeList ts2 ++ r2 →
        ts1 = ts2 ∧ r1 = r2
    | [], [], r1, r2, _, h => ⟨rfl, h⟩
    | [], _ :: _, _, _, hlen, _ => by simp at hlen
    | _ :: _, [], _, _, hlen, _ => by simp at hlen
    | t1 :: ts1, t2 :: ts2, r1, r2, hlen, h => by
        simp only [encodeTypeList, List.append_assoc] at h
        have ⟨ht, hrest⟩ := encodeType_prefix_free t1 t2 (encodeTypeList ts1 ++ r1) (encodeTypeList ts2 ++ r2) h
        have ⟨hts, hr⟩ := encodeTypeList_prefix_free ts1 ts2 r1 r2 (Nat.succ.inj hlen) hrest
        exact ⟨by rw [ht, hts], hr⟩

  /-- Prefix-free property for equal-length named struct field lists. -/
  theorem encodeFieldList_prefix_free :
      ∀ (fs1 fs2 : List (String × ZabiType)) (r1 r2 : List CanonToken),
        fs1.length = fs2.length →
        encodeFieldList fs1 ++ r1 = encodeFieldList fs2 ++ r2 →
        fs1 = fs2 ∧ r1 = r2
    | [], [], r1, r2, _, h => ⟨rfl, h⟩
    | [], _ :: _, _, _, hlen, _ => by simp at hlen
    | _ :: _, [], _, _, hlen, _ => by simp at hlen
    | (n1, t1) :: fs1, (n2, t2) :: fs2, r1, r2, hlen, h => by
        simp only [encodeFieldList, List.cons_append, List.append_assoc,
          List.cons.injEq, CanonToken.strVal.injEq] at h
        rcases h with ⟨hn, htail⟩
        have ⟨ht, hrest⟩ := encodeType_prefix_free t1 t2 (encodeFieldList fs1 ++ r1) (encodeFieldList fs2 ++ r2) htail
        have ⟨hfs, hr⟩ := encodeFieldList_prefix_free fs1 fs2 r1 r2 (Nat.succ.inj hlen) hrest
        exact ⟨by rw [hn, ht, hfs], hr⟩
end

/-- Theorem 1: Canonical type serialization `encodeType` is strictly injective. -/
theorem encodeType_injective {t1 t2 : ZabiType} (h : encodeType t1 = encodeType t2) : t1 = t2 := by
  have h' : encodeType t1 ++ [] = encodeType t2 ++ [] := by simpa using h
  exact (encodeType_prefix_free t1 t2 [] [] h').1

/-- Certified decidable equality on `ZabiType` induced by `encodeType_injective`. -/
instance : DecidableEq ZabiType := fun a b =>
  if h : encodeType a = encodeType b then
    isTrue (encodeType_injective h)
  else
    isFalse (fun heq => h (congrArg encodeType heq))

/-- Canonical encoding of a `CanonicalTypeSig` (domain-separated with `domType`). -/
def encodeCanonicalTypeSig (sig : CanonicalTypeSig) : List CanonToken :=
  .domType :: .ccTag sig.callConv :: .natVal sig.params.length ::
    (encodeTypeList sig.params ++ encodeType sig.retType ++
      encodeStrList sig.effects ++ [.boolVal sig.isOpenEffect, .natVal sig.fipReuseTokens])

/-- Prefix-free property of `encodeCanonicalTypeSig`. -/
theorem encodeCanonicalTypeSig_prefix_free (s1 s2 : CanonicalTypeSig) (r1 r2 : List CanonToken)
    (h : encodeCanonicalTypeSig s1 ++ r1 = encodeCanonicalTypeSig s2 ++ r2) :
    s1 = s2 ∧ r1 = r2 := by
  rcases s1 with ⟨cc1, ps1, rt1, ef1, op1, fip1⟩
  rcases s2 with ⟨cc2, ps2, rt2, ef2, op2, fip2⟩
  simp only [encodeCanonicalTypeSig, List.cons_append, List.append_assoc,
    List.cons.injEq, CanonToken.ccTag.injEq, CanonToken.natVal.injEq] at h
  rcases h with ⟨_, hcc, hplen, hrest1⟩
  have ⟨hps, hrest2⟩ := encodeTypeList_prefix_free ps1 ps2 _ _ hplen hrest1
  have ⟨hrt, hrest3⟩ := encodeType_prefix_free rt1 rt2 _ _ hrest2
  have ⟨hef, hrest4⟩ := encodeStrList_prefix_free ef1 ef2 _ _ hrest3
  simp only [List.nil_append, List.cons.injEq,
    CanonToken.boolVal.injEq, CanonToken.natVal.injEq] at hrest4
  rcases hrest4 with ⟨hop, hfip, hr⟩
  subst hcc; subst hps; subst hrt; subst hef; subst hop; subst hfip
  exact ⟨rfl, hr⟩

/-- Theorem 2: Canonical callable type signature encoding is strictly injective. -/
theorem encodeCanonicalTypeSig_injective {s1 s2 : CanonicalTypeSig}
    (h : encodeCanonicalTypeSig s1 = encodeCanonicalTypeSig s2) : s1 = s2 := by
  have h' : encodeCanonicalTypeSig s1 ++ [] = encodeCanonicalTypeSig s2 ++ [] := by simpa using h
  exact (encodeCanonicalTypeSig_prefix_free s1 s2 [] [] h').1

/-- Certified decidable equality on `CanonicalTypeSig` induced by `encodeCanonicalTypeSig_injective`. -/
instance : DecidableEq CanonicalTypeSig := fun a b =>
  if h : encodeCanonicalTypeSig a = encodeCanonicalTypeSig b then
    isTrue (encodeCanonicalTypeSig_injective h)
  else
    isFalse (fun heq => h (congrArg encodeCanonicalTypeSig heq))

/-- Canonical encoding of a `PerceusHeaderLayout`. -/
def encodePerceusLayout (p : PerceusHeaderLayout) : List CanonToken :=
  [.natVal p.layoutVersion, .natVal p.rcOffset, .intVal p.immortalSentinel, .natVal p.headerBytes]

/-- Canonical encoding of a full `ZabiSignature` binding all 5 ABI axes. -/
def encodeSignature (s : ZabiSignature) : List CanonToken :=
  .domSig :: .natVal s.zabiVersion ::
    (encodePerceusLayout s.perceusLayout ++
      [.natVal s.borrowMask, .boolVal s.cryptosafeBit] ++
      encodeCanonicalTypeSig s.typeSig)

/-- Theorem 3: Full `ZabiSignature` canonical encoding is strictly injective across all 5 ABI axes. -/
theorem encodeSignature_injective {s1 s2 : ZabiSignature}
    (h : encodeSignature s1 = encodeSignature s2) : s1 = s2 := by
  rcases s1 with ⟨v1, ⟨lv1, ro1, is1, hb1⟩, bm1, cs1, ts1⟩
  rcases s2 with ⟨v2, ⟨lv2, ro2, is2, hb2⟩, bm2, cs2, ts2⟩
  simp only [encodeSignature, encodePerceusLayout, List.cons_append, List.nil_append,
    List.cons.injEq, CanonToken.natVal.injEq, CanonToken.intVal.injEq, CanonToken.boolVal.injEq] at h
  rcases h with ⟨_, hv, hlv, hro, his, hhb, hbm, hcs, hts⟩
  have htsEq := encodeCanonicalTypeSig_injective hts
  subst hv; subst hlv; subst hro; subst his; subst hhb; subst hbm; subst hcs; subst htsEq
  rfl

/-- Certified decidable equality on `ZabiSignature` induced by `encodeSignature_injective`. -/
instance : DecidableEq ZabiSignature := fun a b =>
  if h : encodeSignature a = encodeSignature b then
    isTrue (encodeSignature_injective h)
  else
    isFalse (fun heq => h (congrArg encodeSignature heq))

/-- Collision-freedom predicate for a cryptographic hash oracle (modeling SHA-256 / BLAKE3). -/
def CollisionFree (hashFn : List CanonToken → Nat) : Prop :=
  ∀ xs ys, hashFn xs = hashFn ys → xs = ys

/-- Digest of a `ZabiSignature` under hash function `hashFn`. -/
def sigHash (hashFn : List CanonToken → Nat) (s : ZabiSignature) : Nat :=
  hashFn (encodeSignature s)

/-- Theorem 4: Under any collision-free hash function, equal ZABI digests guarantee identical signatures. -/
theorem sigHash_injective_of_collisionFree {hashFn : List CanonToken → Nat}
    (hcf : CollisionFree hashFn) {s1 s2 : ZabiSignature}
    (heq : sigHash hashFn s1 = sigHash hashFn s2) : s1 = s2 :=
  encodeSignature_injective (hcf _ _ heq)

/-! ## Part 3: Fail-Closed Validation (`#abiMismatch`) & Per-Axis Rejection Theorems -/

/-- Fail-closed ZABI v1 signature validation error atom (`#abiMismatch`). -/
inductive ValidationError where
  | abiMismatch
  deriving DecidableEq, Repr

/-- Result monad for fail-closed ZABI v1 validation and `.zed_got` slot publication. -/
inductive BindResult (α : Type) where
  | ok (val : α)
  | err (e : ValidationError)
  deriving DecidableEq, Repr

/-- Canonical ZABI v1 structural signature validator checking all 5 required ABI invariants:
    1. ZABI version (`== ZABI_V1_VERSION` and matches expected),
    2. Perceus header layout (`== canonicalPerceusV1` and matches expected),
    3. Borrow mask (`actual.borrowMask == expected.borrowMask`),
    4. `@cryptosafe` timing bit (`actual.cryptosafeBit == expected.cryptosafeBit`),
    5. Canonical type signature (`encodeCanonicalTypeSig` equality).
    Any mismatch fails closed with `.err .abiMismatch` (`#abiMismatch`). -/
def validateSignature (expected actual : ZabiSignature) : BindResult Unit :=
  if actual.zabiVersion != ZABI_V1_VERSION || actual.zabiVersion != expected.zabiVersion then
    .err .abiMismatch
  else if actual.perceusLayout != canonicalPerceusV1 || actual.perceusLayout != expected.perceusLayout then
    .err .abiMismatch
  else if actual.borrowMask != expected.borrowMask then
    .err .abiMismatch
  else if actual.cryptosafeBit != expected.cryptosafeBit then
    .err .abiMismatch
  else if encodeCanonicalTypeSig actual.typeSig != encodeCanonicalTypeSig expected.typeSig then
    .err .abiMismatch
  else
    .ok ()

/-- Hash-accelerated ZABI v1 signature validator checking version, Perceus layout, and canonical digest. -/
def validateSignatureByHash (hashFn : List CanonToken → Nat)
    (expected actual : ZabiSignature) : BindResult Unit :=
  if actual.zabiVersion != ZABI_V1_VERSION then
    .err .abiMismatch
  else if actual.perceusLayout != canonicalPerceusV1 then
    .err .abiMismatch
  else if sigHash hashFn actual != sigHash hashFn expected then
    .err .abiMismatch
  else
    .ok ()

/-- Theorem 5: Exact characterization of `validateSignature` acceptance. -/
theorem validateSignature_ok_iff (expected actual : ZabiSignature) :
    validateSignature expected actual = .ok () ↔
      actual.zabiVersion = ZABI_V1_VERSION ∧
      actual.perceusLayout = canonicalPerceusV1 ∧
      actual = expected := by
  constructor
  · intro h
    unfold validateSignature at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i h3
          split at h
          · cases h
          · rename_i h4
            split at h
            · cases h
            · rename_i h5
              simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at h1 h2
              simp only [bne_iff_ne, Decidable.not_not] at h3 h4 h5
              have hts : actual.typeSig = expected.typeSig := encodeCanonicalTypeSig_injective h5
              cases actual; cases expected
              simp only at h1 h2 h3 h4 hts
              rcases h1 with ⟨hv1, hveq⟩
              rcases h2 with ⟨hp1, hpeq⟩
              subst hveq; subst hpeq; subst h3; subst h4; subst hts
              exact ⟨hv1, hp1, rfl⟩
  · rintro ⟨hv, hp, rfl⟩
    simp [validateSignature, hv, hp]

/-- Theorem 6: Hash-accelerated validator soundness under any collision-free hash oracle. -/
theorem validateSignatureByHash_sound {hashFn : List CanonToken → Nat}
    (hcf : CollisionFree hashFn) {expected actual : ZabiSignature}
    (h : validateSignatureByHash hashFn expected actual = .ok ()) :
    actual.zabiVersion = ZABI_V1_VERSION ∧
    actual.perceusLayout = canonicalPerceusV1 ∧
    actual = expected := by
  unfold validateSignatureByHash at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        simp only [bne_iff_ne, Decidable.not_not] at h1 h2 h3
        exact ⟨h1, h2, sigHash_injective_of_collisionFree hcf h3⟩

/-- Helper: `validateSignature` either returns `.ok ()` or `.err .abiMismatch`. -/
theorem validateSignature_dichotomy (expected actual : ZabiSignature) :
    validateSignature expected actual = .ok () ∨
    validateSignature expected actual = .err .abiMismatch := by
  cases h : validateSignature expected actual with
  | ok u => cases u; exact Or.inl rfl
  | err e => cases e; exact Or.inr rfl

/-- Theorem 7: Any ZABI version mismatch (or non-v1 version) is rejected fail-closed with `#abiMismatch`. -/
theorem reject_zabi_version_mismatch {expected actual : ZabiSignature}
    (h : actual.zabiVersion ≠ expected.zabiVersion ∨ actual.zabiVersion ≠ ZABI_V1_VERSION) :
    validateSignature expected actual = .err .abiMismatch := by
  rcases validateSignature_dichotomy expected actual with hok | herr
  · have ⟨hv, _, heq⟩ := (validateSignature_ok_iff expected actual).mp hok
    rcases h with hne | hnv1
    · exact absurd (congrArg ZabiSignature.zabiVersion heq) hne
    · exact absurd hv hnv1
  · exact herr

/-- Theorem 8: Any Perceus header layout mismatch (or non-v1 layout) is rejected fail-closed with `#abiMismatch`. -/
theorem reject_perceus_layout_mismatch {expected actual : ZabiSignature}
    (h : actual.perceusLayout ≠ expected.perceusLayout ∨ actual.perceusLayout ≠ canonicalPerceusV1) :
    validateSignature expected actual = .err .abiMismatch := by
  rcases validateSignature_dichotomy expected actual with hok | herr
  · have ⟨_, hp, heq⟩ := (validateSignature_ok_iff expected actual).mp hok
    rcases h with hne | hnp1
    · exact absurd (congrArg ZabiSignature.perceusLayout heq) hne
    · exact absurd hp hnp1
  · exact herr

/-- Theorem 9: Any borrow mask mismatch is rejected fail-closed with `#abiMismatch`. -/
theorem reject_borrow_mask_mismatch {expected actual : ZabiSignature}
    (h : actual.borrowMask ≠ expected.borrowMask) :
    validateSignature expected actual = .err .abiMismatch := by
  rcases validateSignature_dichotomy expected actual with hok | herr
  · have ⟨_, _, heq⟩ := (validateSignature_ok_iff expected actual).mp hok
    exact absurd (congrArg ZabiSignature.borrowMask heq) h
  · exact herr

/-- Theorem 10: Any `@cryptosafe` bit mismatch is rejected fail-closed with `#abiMismatch`. -/
theorem reject_cryptosafe_bit_mismatch {expected actual : ZabiSignature}
    (h : actual.cryptosafeBit ≠ expected.cryptosafeBit) :
    validateSignature expected actual = .err .abiMismatch := by
  rcases validateSignature_dichotomy expected actual with hok | herr
  · have ⟨_, _, heq⟩ := (validateSignature_ok_iff expected actual).mp hok
    exact absurd (congrArg ZabiSignature.cryptosafeBit heq) h
  · exact herr

/-- Theorem 11: Any canonical type signature mismatch is rejected fail-closed with `#abiMismatch`. -/
theorem reject_canonical_type_sig_mismatch {expected actual : ZabiSignature}
    (h : actual.typeSig ≠ expected.typeSig) :
    validateSignature expected actual = .err .abiMismatch := by
  rcases validateSignature_dichotomy expected actual with hok | herr
  · have ⟨_, _, heq⟩ := (validateSignature_ok_iff expected actual).mp hok
    exact absurd (congrArg ZabiSignature.typeSig heq) h
  · exact herr

/-! ## Part 4: Fail-Closed `.zed_got` Slot Publication State Machine -/

abbrev SlotId := Nat
abbrev TargetAddr := Nat

/-- A published `.zed_got` slot entry binding a validated symbol address and its ZABI v1 signature. -/
structure SlotEntry where
  targetAddr : TargetAddr
  sig : ZabiSignature
  deriving DecidableEq

/-- Abstract `.zed_got` table mapping slot indices to optional published entries. -/
structure GotTable where
  slots : SlotId → Option SlotEntry
  publishedCount : Nat

/-- Initial empty `.zed_got` table with zero published slots. -/
def emptyGotTable : GotTable :=
  { slots := fun _ => none, publishedCount := 0 }

/-- Pointwise slot update helper. -/
def updateSlot (f : SlotId → Option SlotEntry) (k : SlotId) (v : Option SlotEntry) :
    SlotId → Option SlotEntry :=
  fun x => if x = k then v else f x

/-- Attempt to validate and publish a symbol into `.zed_got` slot `slot`.
    Rejects fail-closed with `.err .abiMismatch` before any slot mutation if validation fails
    or if `targetAddr = 0`. -/
def publishSlot (tbl : GotTable) (slot : SlotId) (targetAddr : TargetAddr)
    (expected actual : ZabiSignature) : GotTable × BindResult Unit :=
  if targetAddr == 0 then
    (tbl, .err .abiMismatch)
  else
    match validateSignature expected actual with
    | .err e => (tbl, .err e)
    | .ok () =>
        let entry : SlotEntry := { targetAddr := targetAddr, sig := actual }
        let nextTbl : GotTable :=
          { slots := updateSlot tbl.slots slot (some entry)
            publishedCount := tbl.publishedCount + 1 }
        (nextTbl, .ok ())

/-- A single publication request targeting a GOT slot with an actual library signature. -/
structure PublishReq where
  slot : SlotId
  targetAddr : TargetAddr
  actual : ZabiSignature
  deriving DecidableEq

/-- Execute a sequence of publication requests against a fixed host expectation map. -/
def publishTrace (expectedMap : SlotId → ZabiSignature)
    (tbl : GotTable) : List PublishReq → GotTable
  | [] => tbl
  | req :: rest =>
      let (tbl', _) := publishSlot tbl req.slot req.targetAddr (expectedMap req.slot) req.actual
      publishTrace expectedMap tbl' rest

/-- Global `.zed_got` soundness invariant: every published slot has a non-null target address,
    canonical ZABI v1 version and Perceus layout, and exact signature equality with the host expectation. -/
def GotTableSound (expectedMap : SlotId → ZabiSignature) (tbl : GotTable) : Prop :=
  ∀ (slot : SlotId) (entry : SlotEntry),
    tbl.slots slot = some entry →
      entry.targetAddr ≠ 0 ∧
      entry.sig.zabiVersion = ZABI_V1_VERSION ∧
      entry.sig.perceusLayout = canonicalPerceusV1 ∧
      entry.sig = expectedMap slot

/-- Theorem 12: Any ABI mismatch in version, Perceus layout, borrow mask, cryptosafe bit,
    or canonical type signature fails closed with `#abiMismatch` BEFORE slot publication,
    leaving the `.zed_got` table completely unchanged. -/
theorem publishSlot_rejects_mismatch_before_publication
    (tbl : GotTable) (slot : SlotId) (addr : TargetAddr)
    (expected actual : ZabiSignature)
    (hmis :
      actual.zabiVersion ≠ expected.zabiVersion ∨
      actual.zabiVersion ≠ ZABI_V1_VERSION ∨
      actual.perceusLayout ≠ expected.perceusLayout ∨
      actual.perceusLayout ≠ canonicalPerceusV1 ∨
      actual.borrowMask ≠ expected.borrowMask ∨
      actual.cryptosafeBit ≠ expected.cryptosafeBit ∨
      actual.typeSig ≠ expected.typeSig) :
    publishSlot tbl slot addr expected actual = (tbl, .err .abiMismatch) := by
  have herr : validateSignature expected actual = .err .abiMismatch := by
    rcases hmis with h | h | h | h | h | h | h
    · exact reject_zabi_version_mismatch (Or.inl h)
    · exact reject_zabi_version_mismatch (Or.inr h)
    · exact reject_perceus_layout_mismatch (Or.inl h)
    · exact reject_perceus_layout_mismatch (Or.inr h)
    · exact reject_borrow_mask_mismatch h
    · exact reject_cryptosafe_bit_mismatch h
    · exact reject_canonical_type_sig_mismatch h
  unfold publishSlot
  cases haddr : (addr == 0)
  · simp [herr]
  · simp

/-- Theorem 13: Single-step `.zed_got` slot publication preserves `GotTableSound`. -/
theorem publishSlot_preserves_soundness (expectedMap : SlotId → ZabiSignature)
    (tbl : GotTable) (slot : SlotId) (addr : TargetAddr) (actual : ZabiSignature)
    (hsound : GotTableSound expectedMap tbl) :
    GotTableSound expectedMap (publishSlot tbl slot addr (expectedMap slot) actual).1 := by
  unfold publishSlot
  cases haddr : (addr == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hval : validateSignature (expectedMap slot) actual with
    | err e => exact hsound
    | ok u =>
        cases u
        intro s entry hs
        simp only [updateSlot] at hs
        split at hs
        · rename_i heq
          subst heq
          simp only [Option.some.injEq] at hs
          subst hs
          have haddrNe : addr ≠ 0 := by
            intro hz; subst hz; simp at haddr
          have ⟨hv, hp, hsig⟩ := (validateSignature_ok_iff (expectedMap s) actual).mp hval
          exact ⟨haddrNe, hv, hp, hsig⟩
        · exact hsound s entry hs
  · simp only [↓reduceIte]
    exact hsound

/-- Theorem 14: Multi-step trace preservation — starting from an empty `.zed_got` table,
    after any arbitrary sequence of publication requests, every published slot is ABI-sound. -/
theorem publishTrace_sound (expectedMap : SlotId → ZabiSignature) (reqs : List PublishReq) :
    GotTableSound expectedMap (publishTrace expectedMap emptyGotTable reqs) := by
  have hinit : GotTableSound expectedMap emptyGotTable := by
    intro _ _ h; simp [emptyGotTable] at h
  suffices ∀ tbl, GotTableSound expectedMap tbl →
      GotTableSound expectedMap (publishTrace expectedMap tbl reqs) from
    this emptyGotTable hinit
  induction reqs with
  | nil => intro tbl h; exact h
  | cons req rest ih =>
      intro tbl h
      simp only [publishTrace]
      exact ih _ (publishSlot_preserves_soundness expectedMap tbl req.slot req.targetAddr req.actual h)

/-! ## Part 5: Fail-Closed Negative Controls (Concrete Counterexamples) & Positive Witnesses -/

private def sampleTypeSig : CanonicalTypeSig :=
  { callConv := .zedFast
    params := [.i64, .refinedInt true 0 true 1024, .array .f64]
    retType := .tuple [.i64, .bool]
    effects := ["io.clock"]
    isOpenEffect := false
    fipReuseTokens := 0 }

private def sampleExpectedSig : ZabiSignature :=
  { zabiVersion := ZABI_V1_VERSION
    perceusLayout := canonicalPerceusV1
    borrowMask := 0b101
    cryptosafeBit := true
    typeSig := sampleTypeSig }

/-- Counterexample 1: ZABI version skew (`v2` vs `v1`) rejected with `#abiMismatch` before publication. -/
theorem neg_zabi_version_v2_rejected :
    let bad := { sampleExpectedSig with zabiVersion := 2 }
    (publishSlot emptyGotTable 0 0x401000 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 0 0x401000 sampleExpectedSig bad).1.slots 0 = none ∧
    (publishSlot emptyGotTable 0 0x401000 sampleExpectedSig bad).1.publishedCount = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Counterexample 2: Both expected and actual claiming unsupported ZABI v2 still rejected fail-closed. -/
theorem neg_unsupported_v2_both_sides_rejected :
    let v2 := { sampleExpectedSig with zabiVersion := 2 }
    (publishSlot emptyGotTable 0 0x401000 v2 v2).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 0 0x401000 v2 v2).1.slots 0 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 3: Perceus header layout mismatch (`rcOffset = 8` instead of `0`) rejected fail-closed. -/
theorem neg_perceus_rc_offset_mismatch_rejected :
    let bad := { sampleExpectedSig with
      perceusLayout := { canonicalPerceusV1 with rcOffset := 8 } }
    (publishSlot emptyGotTable 1 0x401080 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 1 0x401080 sampleExpectedSig bad).1.slots 1 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 4: Perceus immortal sentinel mismatch (`-2` instead of `-1`) rejected fail-closed. -/
theorem neg_perceus_sentinel_mismatch_rejected :
    let bad := { sampleExpectedSig with
      perceusLayout := { canonicalPerceusV1 with immortalSentinel := -2 } }
    (publishSlot emptyGotTable 2 0x401100 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 2 0x401100 sampleExpectedSig bad).1.slots 2 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 5: Borrow mask mismatch (`0b001` vs `0b101`) rejected fail-closed. -/
theorem neg_borrow_mask_mismatch_rejected :
    let bad := { sampleExpectedSig with borrowMask := 0b001 }
    (publishSlot emptyGotTable 3 0x401180 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 3 0x401180 sampleExpectedSig bad).1.slots 3 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 6: `@cryptosafe` bit mismatch (`false` vs `true`) rejected fail-closed. -/
theorem neg_cryptosafe_bit_mismatch_rejected :
    let bad := { sampleExpectedSig with cryptosafeBit := false }
    (publishSlot emptyGotTable 4 0x401200 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 4 0x401200 sampleExpectedSig bad).1.slots 4 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 7: Canonical type signature mismatch (refined int bound `1025` vs `1024`) rejected fail-closed. -/
theorem neg_refined_int_bound_mismatch_rejected :
    let badTs := { sampleTypeSig with params := [.i64, .refinedInt true 0 true 1025, .array .f64] }
    let bad := { sampleExpectedSig with typeSig := badTs }
    (publishSlot emptyGotTable 5 0x401280 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 5 0x401280 sampleExpectedSig bad).1.slots 5 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 8: Calling convention mismatch (`zedFip` vs `zedFast`) rejected fail-closed. -/
theorem neg_callconv_mismatch_rejected :
    let badTs := { sampleTypeSig with callConv := .zedFip }
    let bad := { sampleExpectedSig with typeSig := badTs }
    (publishSlot emptyGotTable 6 0x401300 sampleExpectedSig bad).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 6 0x401300 sampleExpectedSig bad).1.slots 6 = none :=
  ⟨rfl, rfl⟩

/-- Counterexample 9: Null target address (`0`) rejected fail-closed even when signature matches. -/
theorem neg_null_target_addr_rejected :
    (publishSlot emptyGotTable 7 0 sampleExpectedSig sampleExpectedSig).2 = .err .abiMismatch ∧
    (publishSlot emptyGotTable 7 0 sampleExpectedSig sampleExpectedSig).1.slots 7 = none :=
  ⟨rfl, rfl⟩

/-- Positive witness: Exact ZABI v1 signature publishes slot cleanly with `publishedCount = 1`. -/
theorem pos_valid_zabi_v1_publishes_slot :
    let res := publishSlot emptyGotTable 0 0x401000 sampleExpectedSig sampleExpectedSig
    res.2 = .ok () ∧
    res.1.slots 0 = some { targetAddr := 0x401000, sig := sampleExpectedSig } ∧
    res.1.publishedCount = 1 :=
  ⟨rfl, rfl, rfl⟩

/-! ## Part 6: Zero-Trust Axiom Audit -/

/-- info: 'ZedVerify.ZabiTypeHashInj.encodeType_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encodeType_injective

/-- info: 'ZedVerify.ZabiTypeHashInj.encodeSignature_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encodeSignature_injective

/--
info: 'ZedVerify.ZabiTypeHashInj.sigHash_injective_of_collisionFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sigHash_injective_of_collisionFree

/-- info: 'ZedVerify.ZabiTypeHashInj.validateSignature_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateSignature_ok_iff

/-- info: 'ZedVerify.ZabiTypeHashInj.validateSignatureByHash_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms validateSignatureByHash_sound

/-- info: 'ZedVerify.ZabiTypeHashInj.reject_zabi_version_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reject_zabi_version_mismatch

/-- info: 'ZedVerify.ZabiTypeHashInj.reject_perceus_layout_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reject_perceus_layout_mismatch

/-- info: 'ZedVerify.ZabiTypeHashInj.reject_borrow_mask_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reject_borrow_mask_mismatch

/-- info: 'ZedVerify.ZabiTypeHashInj.reject_cryptosafe_bit_mismatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reject_cryptosafe_bit_mismatch

/--
info: 'ZedVerify.ZabiTypeHashInj.reject_canonical_type_sig_mismatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms reject_canonical_type_sig_mismatch

/--
info: 'ZedVerify.ZabiTypeHashInj.publishSlot_rejects_mismatch_before_publication' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms publishSlot_rejects_mismatch_before_publication

/-- info: 'ZedVerify.ZabiTypeHashInj.publishTrace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms publishTrace_sound

/-- info: 'ZedVerify.ZabiTypeHashInj.neg_zabi_version_v2_rejected' does not depend on any axioms -/
#guard_msgs in #print axioms neg_zabi_version_v2_rejected

/-- info: 'ZedVerify.ZabiTypeHashInj.pos_valid_zabi_v1_publishes_slot' does not depend on any axioms -/
#guard_msgs in #print axioms pos_valid_zabi_v1_publishes_slot

end ZedVerify.ZabiTypeHashInj
