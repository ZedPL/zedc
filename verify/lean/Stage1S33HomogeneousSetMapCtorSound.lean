/-
  Wave 40 — Stage 1 S33 Homogeneous `Set(..)` and `Map(..)` Constructor Soundness Proofs
  (`w40_lean_stage1s33homogeneoussetmapctorso`).
  Models:
  1. C99 Runtime `S1RcHdr` Object Kind Bitfield & Typed Heap (`rt_shim.c:237-270, 817-822`):
     - Exact 3-bit `S1HdrKind` tags (`0 = S1_KIND_STR`, `1 = S1_KIND_ARR`, `2 = S1_KIND_ARR_LEAF`,
       `3 = S1_KIND_ARR_INNER`, `4 = S1_KIND_MAP_NODE`, `5 = S1_KIND_BOX`, `6 = S1_KIND_PAIR`,
       `7 = S1_KIND_BOX_BIG`), 13-bit `aux` field (including `S1MapNode` `key_rc` bit 0 and
       `val_rc` bit 1), and 48-bit `hi48` metadata word.
     - Exact bitfield pack/unpack round-trip proofs (`unpackKind_packMeta`, `unpackAux_packMeta`,
       `unpackHi48_packMeta`) and disjointness across all 8 runtime object kinds.
     - Explicit distinction between unboxed scalar words (`WordVal.wScalar`) and heap pointers
       (`WordVal.wPtr`), with a `HeapWellTyped` invariant binding each live allocation's
       `S1RcHdr.kind` and `aux` arity to its concrete payload representation.
  2. Stage 1 Type System, `s1_map_key_kind`, & Canonical Key Representation Tags (`KeyReprTag`)
     (`zed/selfhost/stage1_driver/lower_box_pred.zed:306-313`, `lower_builtins_ext.zed:119-178`):
     - Models `s1_map_key_kind` (`0` scalar, `1` str/bytes, `2` tagged pair, `n >= 2` tuple arity,
       `-1` generic heap container) and `set_key_is_rc`.
     - Defines canonical `KeyReprTag` (`rScalar`, `rStr`, `rTaggedPair`, `rTuple arity`,
       `rGenericVal hdrKind`) and `classifyKeyRepr : S1Type -> Option KeyReprTag` (strictly
       refusing ambiguous `#any` keys).
     - Proves `classifyKeyRepr` agrees exactly with `mapKeyKind` and `keyIsRc`, and establishes
       computable/propositional equivalence (`checkWordRepr_iff`) for `WordMatchesRepr`.
  3. Memory-Checked AVL Key Comparison, Key Hashing, & Perceus Key/Value RC Drop
     (`rt_shim.c:7110-7131, 7198-7207, 7252-7299`):
     - Models `safeKeyCmp`, `safeKeyHash`, and `safeWordRcDrop` with explicit `FaultKind`
       traps on raw-scalar pointer dereference (`segfaultScalarDeref`), dangling pointers
       (`segfaultDanglingPtr`), `S1RcHdr.kind` mismatch (`segfaultHdrKindMismatch`),
       out-of-bounds tuple slot reads (`segfaultTupleArityOob`), scalar/pointer confusion
       (`segfaultPtrAsScalar`), and scalar Perceus header drops (`segfaultRcDropScalar`).
     - Proves `safeKeyCmp`, `safeKeyHash`, and `safeWordRcDrop` are 100% fault-free and
       reflexive/deterministic whenever operands satisfy `WordMatchesRepr h rep`.
  4. Persistent Perceus AVL Tree Operations (`AvlTree`) & Homogeneity Preservation
     (`rt_shim.c:7140-7504`):
     - Full executable AVL tree with `avlRotLeft`, `avlRotRight`, `avlBalance`, `avlInsert`,
       `avlContains`, `avlLookup`, `avlRemove`, `avlHashAllKeys`, and `avlDropAll`.
     - Defines `AvlKeyHomogeneous h rep t` and `AvlValRcConsistent h vRc t` and proves that
       rotations, rebalancing, insertion, lookup, membership, removal, full-tree key hashing,
       and Perceus teardown ALL preserve homogeneity and NEVER segfault.
  5. S33 `Set(..)` and `Map(..)` Constructor Homogeneity Enforcement & Universal Soundness:
     - Models both the S33 checked constructors (`checkSetCtor` / `evalSetCtorChecked` and
       `checkMapCtor` / `evalMapCtorChecked`) requiring all keys/elements to unify to one common
       `KeyReprTag` (plus value RC homogeneity for `Map(..)`), and the pre-S33 unchecked
       per-element lowering (`evalSetCtorUnchecked` / `evalMapCtorUnchecked`).
     - Proves universal soundness (`evalSetCtorChecked_sound`, `evalMapCtorChecked_sound`,
       `empty_set_map_ctor_sound`, `master_s33_homogeneous_set_map_ctor_sound`).
  6. Concrete Positive Controls & 7 Adversarial Negative-Control Counterexamples:
     - Proves concrete mixed-key constructors (`Set(1, "alpha")`, `Map(("alpha", 1), (42, 2))`,
       `Set("alpha", #ok(7))`, `Map(((1,2), 10), ((1,2,3), 20))`, `Set([1,2], "alpha")`,
       `Set(x : #any)`, and mixed value-RC `Map((1, "alpha"), (2, 99))`) segfault under
       unchecked lowering and are deterministically rejected at compile time by S33.
  Standalone zero-trust Lean 4.36 proof (zero external imports, standard core foundations only).
-/

namespace ZedVerify.Stage1S33HomogeneousSetMapCtorSound

/-! ============================================================================
    PART 1: `S1RcHdr` OBJECT KINDS, BITFIELD PACKING, & TYPED RUNTIME HEAP
    ============================================================================ -/
/-- The 8 runtime heap object kind tags encoded in the low 3 bits of `S1RcHdr.meta`
    (mirrors `S1_KIND_STR .. S1_KIND_BOX_BIG` in `rt_shim.c:237-270`). -/
inductive S1HdrKind where
  | kStr | kArr | kArrLeaf | kArrInner | kMapNode | kBox | kPair | kBoxBig
  deriving DecidableEq, Repr
/-- Encodes `S1HdrKind` into its 3-bit runtime integer (`0..7`). -/
def S1HdrKind.toNat : S1HdrKind → Nat
  | .kStr => 0 | .kArr => 1 | .kArrLeaf => 2 | .kArrInner => 3
  | .kMapNode => 4 | .kBox => 5 | .kPair => 6 | .kBoxBig => 7
/-- Decodes a 3-bit integer (`0..7`) back into `S1HdrKind`. -/
def S1HdrKind.decodeNat : Nat → Option S1HdrKind
  | 0 => some .kStr | 1 => some .kArr | 2 => some .kArrLeaf | 3 => some .kArrInner
  | 4 => some .kMapNode | 5 => some .kBox | 6 => some .kPair | 7 => some .kBoxBig
  | _ => none
theorem S1HdrKind.toNat_lt_eight (k : S1HdrKind) : k.toNat < 8 := by
  cases k <;> decide
theorem S1HdrKind.decodeNat_toNat (k : S1HdrKind) : S1HdrKind.decodeNat k.toNat = some k := by
  cases k <;> rfl
theorem S1HdrKind.toNat_injective {a b : S1HdrKind} (h : a.toNat = b.toNat) : a = b := by
  have h1 : S1HdrKind.decodeNat a.toNat = S1HdrKind.decodeNat b.toNat := congrArg S1HdrKind.decodeNat h
  rw [S1HdrKind.decodeNat_toNat, S1HdrKind.decodeNat_toNat] at h1
  injection h1
/-- Models the 16-byte `S1RcHdr` prefix (`rc`, `kind`, `aux`, `hi48`). -/
structure S1RcHdr where
  rc   : Nat
  kind : S1HdrKind
  aux  : Nat
  hi48 : Nat
  deriving DecidableEq, Repr
/-- Packs `(kind, aux, hi48)` into the 64-bit `S1RcHdr.meta` word
    (mirrors `s1_meta_pack(kind, aux, hi48)` in `rt_shim.c`:
    bits `0..2` = kind, bits `3..15` = aux mod 8192, bits `16..63` = hi48). -/
def packMeta (k : S1HdrKind) (aux : Nat) (hi48 : Nat) : Nat :=
  k.toNat + 8 * (aux % 8192) + 65536 * hi48
/-- Extracts the 3-bit `kind` field (`meta % 8`) from a packed `S1RcHdr.meta` word. -/
def unpackKindNat (metaWord : Nat) : Nat :=
  metaWord % 8
/-- Extracts the 13-bit `aux` field (`(meta / 8) % 8192`) from a packed `S1RcHdr.meta` word. -/
def unpackAux (metaWord : Nat) : Nat :=
  (metaWord / 8) % 8192
/-- Extracts the upper `hi48` field (`meta / 65536`) from a packed `S1RcHdr.meta` word. -/
def unpackHi48 (metaWord : Nat) : Nat :=
  metaWord / 65536
theorem unpackKindNat_packMeta (k : S1HdrKind) (aux hi48 : Nat) :
    unpackKindNat (packMeta k aux hi48) = k.toNat := by
  unfold unpackKindNat packMeta
  have hk : k.toNat < 8 := k.toNat_lt_eight
  omega
theorem unpackAux_packMeta (k : S1HdrKind) (aux hi48 : Nat) (haux : aux < 8192) :
    unpackAux (packMeta k aux hi48) = aux := by
  unfold unpackAux packMeta
  have hk : k.toNat < 8 := k.toNat_lt_eight
  omega
theorem unpackHi48_packMeta (k : S1HdrKind) (aux hi48 : Nat) :
    unpackHi48 (packMeta k aux hi48) = hi48 := by
  unfold unpackHi48 packMeta
  have hk : k.toNat < 8 := k.toNat_lt_eight
  have hm : aux % 8192 < 8192 := Nat.mod_lt aux (by decide)
  omega
/-- Encodes `S1MapNode` RC bits (`key_rc` in bit 0, `val_rc` in bit 1) into `aux`. -/
def mapNodeAux (keyRc valRc : Bool) : Nat :=
  (if keyRc then 1 else 0) + (if valRc then 2 else 0)
def mapNodeKeyRc (aux : Nat) : Bool := (aux % 2) == 1
def mapNodeValRc (aux : Nat) : Bool := ((aux / 2) % 2) == 1
theorem mapNodeKeyRc_aux (kRc vRc : Bool) : mapNodeKeyRc (mapNodeAux kRc vRc) = kRc := by
  cases kRc <;> cases vRc <;> rfl
theorem mapNodeValRc_aux (kRc vRc : Bool) : mapNodeValRc (mapNodeAux kRc vRc) = vRc := by
  cases kRc <;> cases vRc <;> rfl
theorem mapNodeAux_lt_8192 (kRc vRc : Bool) : mapNodeAux kRc vRc < 8192 := by
  cases kRc <;> cases vRc <;> decide
/-- A 64-bit runtime word in Zed Stage 1: either an unboxed scalar (`int`, `bool`, `char`, `f64`,
    `unit`) or a non-null heap pointer referencing an `S1RcHdr`-prefixed allocation. -/
inductive WordVal where
  | wScalar (z : Int)
  | wPtr (addr : Nat)
  deriving DecidableEq, Repr
/-- Concrete heap object payloads corresponding to `S1HdrKind`. -/
inductive HeapPayload where
  | pStr (bytes : List Nat)
  | pArr (elems : List WordVal)
  | pMapNode (keyRc valRc : Bool) (key val : WordVal)
  | pBox (words : List WordVal)
  | pPair (tag : Nat) (payload : WordVal)
  | pBoxBig (words : List WordVal)
  deriving DecidableEq, Repr
/-- Canonical `S1HdrKind` required for each `HeapPayload` variant. -/
def HeapPayload.expectedKind : HeapPayload → S1HdrKind
  | .pStr _          => .kStr
  | .pArr _          => .kArr
  | .pMapNode _ _ _ _ => .kMapNode
  | .pBox _          => .kBox
  | .pPair _ _       => .kPair
  | .pBoxBig _       => .kBoxBig
/-- A single Perceus-managed heap allocation combining its 16-byte `S1RcHdr` and payload. -/
structure HeapObj where
  hdr     : S1RcHdr
  payload : HeapPayload
  deriving DecidableEq, Repr
/-- Heap state mapping non-zero addresses to live `HeapObj` allocations (`none` = unallocated/freed). -/
abbrev Heap := Nat → Option HeapObj
/-- Well-formedness predicate for a single heap object:
    1. Live (`hdr.rc > 0`),
    2. `hdr.kind` matches `payload.expectedKind`,
    3. For `pBox`/`pBoxBig`, `hdr.aux` equals the exact word count (`words.length`). -/
def HeapObj.WellFormed (obj : HeapObj) : Prop :=
  0 < obj.hdr.rc ∧
  obj.hdr.kind = obj.payload.expectedKind ∧
  (match obj.payload with
   | .pBox ws    => obj.hdr.aux = ws.length
   | .pBoxBig ws => obj.hdr.aux = ws.length
   | _           => True)
/-- Global heap invariant: every live allocation in `h` is `HeapObj.WellFormed`. -/
def HeapWellFormed (h : Heap) : Prop :=
  ∀ addr obj, h addr = some obj → obj.WellFormed

/-! ============================================================================
    PART 2: STAGE 1 TYPES (`S1Type`), `s1_map_key_kind`, & `KeyReprTag`
    ============================================================================ -/
/-- Stage 1 static type subset relevant to `Set(..)` and `Map(..)` key/element classification. -/
inductive S1Type where
  | anyTy
  | intTy
  | boolTy
  | charTy
  | f64Ty
  | unitTy
  | strTy
  | bytesTy
  | arrayTy (elem : S1Type)
  | recordTy (sid : Nat) (arity : Nat)
  | mapTy (key : S1Type) (val : S1Type)
  | setTy (elem : S1Type)
  | tupleTy (elems : List S1Type)
  | atomTy (aid : Nat)
  | atomValTy (aid : Nat) (payload : S1Type)
  | unionTy (members : List S1Type)
  deriving Repr
/-- Mirrors `s1_type_is_tagged` in `s1_types.zed`: atoms, payload atoms, and unions use a 2-word
    tagged representation boxed into `S1_KIND_PAIR` when stored in a 1-word AVL key/value slot. -/
def isTagged : S1Type → Bool
  | .atomTy _      => true
  | .atomValTy _ _ => true
  | .unionTy _     => true
  | _              => false
/-- Mirrors `s1_map_key_kind_impl` in `zed/selfhost/stage1_driver/lower_box_pred.zed:306-313`. -/
def mapKeyKind (kty : S1Type) : Int :=
  if isTagged kty then 2
  else
    match kty with
    | .strTy | .bytesTy => 1
    | .arrayTy _ | .recordTy _ _ | .mapTy _ _ | .setTy _ => -1
    | .tupleTy ts => if ts.length ≥ 2 then Int.ofNat ts.length else 0
    | _ => 0
/-- Mirrors `set_key_is_rc` / `s1_type_word_is_rc` in `lower_builtins_ext.zed` and `rc_meta.zed`:
    returns `true` iff a 64-bit word of static type `ty` owns a Perceus RC heap pointer. -/
def wordIsRc : S1Type → Bool
  | .strTy | .bytesTy | .arrayTy _ | .recordTy _ _ | .mapTy _ _ | .setTy _
  | .atomTy _ | .atomValTy _ _ | .unionTy _ => true
  | .tupleTy ts => decide (ts.length ≥ 2)
  | _ => false
/-- Canonical representation tag that S33 requires all keys/elements of a `Set(..)` or `Map(..)`
    constructor to unify to. Uniquely determines:
    1. The C99 `kkind` comparison/hashing dispatch tag,
    2. Whether keys are Perceus RC heap pointers (`key_rc` bit in `S1MapNode` header),
    3. The exact `S1RcHdr.kind` (and tuple arity) that every AVL node key pointer MUST carry! -/
inductive KeyReprTag where
  | rScalar                         -- kkind = 0, unboxed scalar word, key_rc = false
  | rStr                            -- kkind = 1, S1_KIND_STR pointer, key_rc = true
  | rTaggedPair                     -- kkind = 2, S1_KIND_PAIR pointer, key_rc = true
  | rTuple (arity : Nat)            -- kkind = arity (>= 2), S1_KIND_BOX/BOX_BIG, key_rc = true
  | rGenericVal (hdr : S1HdrKind)   -- kkind = -1, S1_KIND_ARR / S1_KIND_MAP_NODE / S1_KIND_BOX
  deriving DecidableEq, Repr
/-- The `rt_shim.c` integer `kkind` tag corresponding to a `KeyReprTag`. -/
def KeyReprTag.kkind : KeyReprTag → Int
  | .rScalar       => 0
  | .rStr          => 1
  | .rTaggedPair   => 2
  | .rTuple n      => Int.ofNat n
  | .rGenericVal _ => -1
/-- Whether keys with representation `rep` are Perceus RC-managed heap pointers (`key_rc` bit). -/
def KeyReprTag.isRc : KeyReprTag → Bool
  | .rScalar => false
  | _        => true
/-- Classifies a concrete Stage 1 static `S1Type` into its unique `KeyReprTag`.
    Strictly returns `none` for `#any` (ambiguous/unclassified key representation) and for
    malformed `< 2`-element tuples whose boxing layout is ambiguous. -/
def classifyKeyRepr : S1Type → Option KeyReprTag
  | .anyTy => none
  | .intTy | .boolTy | .charTy | .f64Ty | .unitTy => some .rScalar
  | .strTy | .bytesTy => some .rStr
  | .atomTy _ | .atomValTy _ _ | .unionTy _ => some .rTaggedPair
  | .tupleTy ts => if ts.length ≥ 2 then some (.rTuple ts.length) else none
  | .arrayTy _ => some (.rGenericVal .kArr)
  | .recordTy _ _ => some (.rGenericVal .kBox)
  | .mapTy _ _ | .setTy _ => some (.rGenericVal .kMapNode)
theorem classifyKeyRepr_any_none : classifyKeyRepr .anyTy = none := rfl
theorem classifyKeyRepr_kkind_agree {ty : S1Type} {rep : KeyReprTag}
    (h : classifyKeyRepr ty = some rep) : mapKeyKind ty = rep.kkind := by
  cases ty with
  | anyTy => simp [classifyKeyRepr] at h
  | intTy | boolTy | charTy | f64Ty | unitTy =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | strTy | bytesTy =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | atomTy _ | atomValTy _ _ | unionTy _ =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | arrayTy _ | recordTy _ _ | mapTy _ _ | setTy _ =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | tupleTy ts =>
    simp only [classifyKeyRepr] at h
    split at h
    · rename_i hge
      injection h with hEq
      subst hEq
      simp [mapKeyKind, isTagged, hge, KeyReprTag.kkind]
    · simp at h
theorem classifyKeyRepr_rc_agree {ty : S1Type} {rep : KeyReprTag}
    (h : classifyKeyRepr ty = some rep) : wordIsRc ty = rep.isRc := by
  cases ty with
  | anyTy => simp [classifyKeyRepr] at h
  | intTy | boolTy | charTy | f64Ty | unitTy =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | strTy | bytesTy =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | atomTy _ | atomValTy _ _ | unionTy _ =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | arrayTy _ | recordTy _ _ | mapTy _ _ | setTy _ =>
    simp [classifyKeyRepr] at h; subst h; rfl
  | tupleTy ts =>
    simp only [classifyKeyRepr] at h
    split at h
    · rename_i hge
      injection h with hEq
      subst hEq
      simp [wordIsRc, hge, KeyReprTag.isRc]
    · simp at h
theorem classifyKeyRepr_tuple_arity_ge_two {ty : S1Type} {n : Nat}
    (h : classifyKeyRepr ty = some (.rTuple n)) : n ≥ 2 := by
  cases ty with
  | tupleTy ts =>
    simp only [classifyKeyRepr] at h
    split at h
    · rename_i hge
      injection h with hEq
      injection hEq with hN
      omega
    · simp at h
  | anyTy | intTy | boolTy | charTy | f64Ty | unitTy | strTy | bytesTy
  | atomTy _ | atomValTy _ _ | unionTy _ | arrayTy _ | recordTy _ _
  | mapTy _ _ | setTy _ =>
    simp [classifyKeyRepr] at h
/-- Runtime representation invariant: word `w` in heap `h` genuinely matches `KeyReprTag` `rep`,
    including live `S1RcHdr`, exact `S1RcHdr.kind`, and exact payload/arity alignment! -/
def WordMatchesRepr (h : Heap) (rep : KeyReprTag) (w : WordVal) : Prop :=
  match rep, w with
  | .rScalar, .wScalar _ => True
  | .rStr, .wPtr addr =>
    ∃ obj bs, h addr = some obj ∧ 0 < obj.hdr.rc ∧
      obj.hdr.kind = .kStr ∧ obj.payload = .pStr bs
  | .rTaggedPair, .wPtr addr =>
    ∃ obj tag pv, h addr = some obj ∧ 0 < obj.hdr.rc ∧
      obj.hdr.kind = .kPair ∧ obj.payload = .pPair tag pv
  | .rTuple n, .wPtr addr =>
    n ≥ 2 ∧
    ∃ obj ws, h addr = some obj ∧ 0 < obj.hdr.rc ∧
      ((obj.hdr.kind = .kBox ∧ obj.payload = .pBox ws) ∨
       (obj.hdr.kind = .kBoxBig ∧ obj.payload = .pBoxBig ws)) ∧
      ws.length = n
  | .rGenericVal k, .wPtr addr =>
    ∃ obj, h addr = some obj ∧ 0 < obj.hdr.rc ∧ obj.hdr.kind = k
  | _, _ => False
/-- Executable boolean verifier for `WordMatchesRepr h rep w`. -/
def checkWordRepr (h : Heap) (rep : KeyReprTag) (w : WordVal) : Bool :=
  match rep, w with
  | .rScalar, .wScalar _ => true
  | .rStr, .wPtr addr =>
    match h addr with
    | some obj => decide (0 < obj.hdr.rc) && (obj.hdr.kind == .kStr) &&
                  (match obj.payload with | .pStr _ => true | _ => false)
    | none => false
  | .rTaggedPair, .wPtr addr =>
    match h addr with
    | some obj => decide (0 < obj.hdr.rc) && (obj.hdr.kind == .kPair) &&
                  (match obj.payload with | .pPair _ _ => true | _ => false)
    | none => false
  | .rTuple n, .wPtr addr =>
    decide (n ≥ 2) &&
    match h addr with
    | some obj =>
      decide (0 < obj.hdr.rc) &&
      match obj.hdr.kind, obj.payload with
      | .kBox, .pBox ws       => ws.length == n
      | .kBoxBig, .pBoxBig ws => ws.length == n
      | _, _                  => false
    | none => false
  | .rGenericVal k, .wPtr addr =>
    match h addr with
    | some obj => decide (0 < obj.hdr.rc) && (obj.hdr.kind == k)
    | none => false
  | _, _ => false
/-- Equivalence between executable `checkWordRepr` and propositional `WordMatchesRepr`. -/
theorem checkWordRepr_iff (h : Heap) (rep : KeyReprTag) (w : WordVal) :
    checkWordRepr h rep w = true ↔ WordMatchesRepr h rep w := by
  cases rep <;> cases w
  · simp [checkWordRepr, WordMatchesRepr]
  · simp [checkWordRepr, WordMatchesRepr]
  · simp [checkWordRepr, WordMatchesRepr]
  · rename_i addr
    simp only [checkWordRepr, WordMatchesRepr]
    cases haddr : h addr with
    | none => simp
    | some obj =>
      rcases obj with ⟨hdr, pay⟩
      cases pay <;> simp [Bool.and_eq_true]
  · simp [checkWordRepr, WordMatchesRepr]
  · rename_i addr
    simp only [checkWordRepr, WordMatchesRepr]
    cases haddr : h addr with
    | none => simp
    | some obj =>
      rcases obj with ⟨hdr, pay⟩
      cases pay <;> simp [Bool.and_eq_true]
  · simp [checkWordRepr, WordMatchesRepr]
  · rename_i n addr
    simp only [checkWordRepr, WordMatchesRepr]
    cases haddr : h addr with
    | none => simp
    | some obj =>
      rcases obj with ⟨⟨rc, kind, aux, hi48⟩, pay⟩
      cases kind <;> cases pay <;> simp [Bool.and_eq_true]
  · simp [checkWordRepr, WordMatchesRepr]
  · rename_i k addr
    simp only [checkWordRepr, WordMatchesRepr]
    cases haddr : h addr with
    | none => simp
    | some obj =>
      simp [Bool.and_eq_true]
/-- Value-slot RC consistency: if `vRc = true`, the stored value word is a live heap pointer;
    if `vRc = false`, no RC dereference occurs on drop. -/
def ValWordMatchesRc (h : Heap) (vRc : Bool) (w : WordVal) : Prop :=
  match vRc with
  | false => True
  | true  => ∃ addr obj, w = .wPtr addr ∧ h addr = some obj ∧ 0 < obj.hdr.rc

/-! ============================================================================
    PART 3: SAFE MEMORY-CHECKED KEY COMPARISON, KEY HASHING, & PERCEUS RC DROP
    ============================================================================ -/
/-- Runtime memory-safety faults triggered when an AVL operation dereferences a key or value
    whose actual runtime representation / `S1RcHdr.kind` disagrees with the assumed tag. -/
inductive FaultKind where
  | segfaultScalarDeref (z : Int) (expected : KeyReprTag)
  | segfaultPtrAsScalar (addr : Nat)
  | segfaultDanglingPtr (addr : Nat)
  | segfaultHdrKindMismatch (addr : Nat) (expected actual : S1HdrKind)
  | segfaultTupleArityOob (addr : Nat) (expected actual : Nat)
  | segfaultPayloadCorrupt (addr : Nat)
  | segfaultRcDropScalar (z : Int)
  deriving DecidableEq, Repr
/-- Execution result distinguishing clean results from runtime memory faults. -/
abbrev ExecResult (α : Type) := Except FaultKind α
/-- Three-way total comparison outcome (`<`, `=`, `>`). -/
inductive CmpOrd where
  | lt
  | eq
  | gt
  deriving DecidableEq, Repr
/-- Lexicographic integer comparison (`s1_scalar_cmp`). -/
def cmpInt (a b : Int) : CmpOrd :=
  if a < b then .lt else if a > b then .gt else .eq
theorem cmpInt_refl (a : Int) : cmpInt a a = .eq := by
  simp [cmpInt]
/-- Lexicographic byte-list comparison (`s1_str_cmp_fast_nonnull`). -/
def cmpNatList : List Nat → List Nat → CmpOrd
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    if x < y then .lt else if x > y then .gt else cmpNatList xs ys
theorem cmpNatList_refl (xs : List Nat) : cmpNatList xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cmpNatList, ih]
/-- Deterministic word comparison used inside tuple/pair payloads (`s1_scalar_cmp`). -/
def cmpWordRaw : WordVal → WordVal → CmpOrd
  | .wScalar a, .wScalar b => cmpInt a b
  | .wPtr a, .wPtr b       => if a < b then .lt else if a > b then .gt else .eq
  | .wScalar _, .wPtr _    => .lt
  | .wPtr _, .wScalar _    => .gt
theorem cmpWordRaw_refl (w : WordVal) : cmpWordRaw w w = .eq := by
  cases w with
  | wScalar z => simp [cmpWordRaw, cmpInt]
  | wPtr a => simp [cmpWordRaw]
/-- Lexicographic comparison of the first `n` words of two tuple payloads (`rt_shim.c:7124-7128`). -/
def cmpWordList : List WordVal → List WordVal → CmpOrd
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
    match cmpWordRaw x y with
    | .eq => cmpWordList xs ys
    | ord => ord
theorem cmpWordList_refl (ws : List WordVal) : cmpWordList ws ws = .eq := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [cmpWordList, cmpWordRaw_refl, ih]
/-- Structural comparison on `HeapPayload` for generic `kkind = -1` (`s1_val_cmp`). -/
def cmpPayloadGeneric : HeapPayload → HeapPayload → CmpOrd
  | .pStr a, .pStr b => cmpNatList a b
  | .pArr a, .pArr b => cmpWordList a b
  | .pBox a, .pBox b => cmpWordList a b
  | .pBoxBig a, .pBoxBig b => cmpWordList a b
  | .pPair t1 p1, .pPair t2 p2 =>
    if t1 < t2 then .lt else if t1 > t2 then .gt else cmpWordRaw p1 p2
  | .pMapNode _ _ k1 v1, .pMapNode _ _ k2 v2 =>
    match cmpWordRaw k1 k2 with
    | .eq => cmpWordRaw v1 v2
    | ord => ord
  | p1, p2 =>
    if p1.expectedKind.toNat < p2.expectedKind.toNat then .lt
    else if p1.expectedKind.toNat > p2.expectedKind.toNat then .gt
    else .eq
theorem cmpPayloadGeneric_refl (p : HeapPayload) : cmpPayloadGeneric p p = .eq := by
  cases p with
  | pStr bs => simp [cmpPayloadGeneric, cmpNatList_refl]
  | pArr ws => simp [cmpPayloadGeneric, cmpWordList_refl]
  | pBox ws => simp [cmpPayloadGeneric, cmpWordList_refl]
  | pBoxBig ws => simp [cmpPayloadGeneric, cmpWordList_refl]
  | pPair t v => simp [cmpPayloadGeneric, cmpWordRaw_refl]
  | pMapNode kr vr k v => simp [cmpPayloadGeneric, cmpWordRaw_refl]
/-- Dereferences a live `S1_KIND_STR` object in `h`, faulting on scalar deref, dangling pointer,
    or `S1RcHdr.kind` mismatch (models `s1_as_str` / `s1_m_insert_fast` `kkind == 1`). -/
def derefStr (h : Heap) (w : WordVal) : ExecResult (List Nat) :=
  match w with
  | .wScalar z => .error (.segfaultScalarDeref z .rStr)
  | .wPtr addr =>
    match h addr with
    | none => .error (.segfaultDanglingPtr addr)
    | some obj =>
      if obj.hdr.rc == 0 then .error (.segfaultDanglingPtr addr)
      else if obj.hdr.kind != .kStr then .error (.segfaultHdrKindMismatch addr .kStr obj.hdr.kind)
      else
        match obj.payload with
        | .pStr bs => .ok bs
        | _        => .error (.segfaultPayloadCorrupt addr)
/-- Dereferences a live `S1_KIND_PAIR` object in `h`, faulting on scalar deref, dangling pointer,
    or `S1RcHdr.kind` mismatch (models `s1_key_cmp` `kkind == 2` tagged pair path). -/
def derefPair (h : Heap) (w : WordVal) : ExecResult (Nat × WordVal) :=
  match w with
  | .wScalar z => .error (.segfaultScalarDeref z .rTaggedPair)
  | .wPtr addr =>
    match h addr with
    | none => .error (.segfaultDanglingPtr addr)
    | some obj =>
      if obj.hdr.rc == 0 then .error (.segfaultDanglingPtr addr)
      else if obj.hdr.kind != .kPair then .error (.segfaultHdrKindMismatch addr .kPair obj.hdr.kind)
      else
        match obj.payload with
        | .pPair tag pv => .ok (tag, pv)
        | _             => .error (.segfaultPayloadCorrupt addr)
/-- Dereferences a live `n`-word tuple (`S1_KIND_BOX` or `S1_KIND_BOX_BIG`) in `h`,
    faulting on scalar deref, dangling pointer, wrong `S1RcHdr.kind`, or arity OOB
    (models `s1_key_cmp` `kkind >= 2` tuple loop `for (i = 0; i < kkind; ++i) ta[i]`). -/
def derefTuple (h : Heap) (arity : Nat) (w : WordVal) : ExecResult (List WordVal) :=
  match w with
  | .wScalar z => .error (.segfaultScalarDeref z (.rTuple arity))
  | .wPtr addr =>
    match h addr with
    | none => .error (.segfaultDanglingPtr addr)
    | some obj =>
      if obj.hdr.rc == 0 then .error (.segfaultDanglingPtr addr)
      else
        match obj.hdr.kind, obj.payload with
        | .kBox, .pBox ws =>
          if ws.length < arity then .error (.segfaultTupleArityOob addr arity ws.length)
          else .ok (ws.take arity)
        | .kBoxBig, .pBoxBig ws =>
          if ws.length < arity then .error (.segfaultTupleArityOob addr arity ws.length)
          else .ok (ws.take arity)
        | k, _ => .error (.segfaultHdrKindMismatch addr .kBox k)
/-- Dereferences a live generic heap object of expected `S1HdrKind` `expectedKind`
    (models `s1_val_cmp` `kkind == -1`). -/
def derefGeneric (h : Heap) (expectedKind : S1HdrKind) (w : WordVal) : ExecResult HeapPayload :=
  match w with
  | .wScalar z => .error (.segfaultScalarDeref z (.rGenericVal expectedKind))
  | .wPtr addr =>
    match h addr with
    | none => .error (.segfaultDanglingPtr addr)
    | some obj =>
      if obj.hdr.rc == 0 then .error (.segfaultDanglingPtr addr)
      else if obj.hdr.kind != expectedKind then
        .error (.segfaultHdrKindMismatch addr expectedKind obj.hdr.kind)
      else .ok obj.payload
/-- Memory-checked AVL key comparison (`s1_key_cmp` / `s1_key_cmp_fast` / `s1_m_insert_fast`).
    Every dereference explicitly verifies `S1RcHdr` liveness, `S1RcHdr.kind`, and tuple arity! -/
def safeKeyCmp (h : Heap) (rep : KeyReprTag) (a b : WordVal) : ExecResult CmpOrd :=
  match rep with
  | .rScalar =>
    match a, b with
    | .wScalar za, .wScalar zb => .ok (cmpInt za zb)
    | .wPtr addr, _            => .error (.segfaultPtrAsScalar addr)
    | _, .wPtr addr            => .error (.segfaultPtrAsScalar addr)
  | .rStr => do
    let ba ← derefStr h a
    let bb ← derefStr h b
    pure (cmpNatList ba bb)
  | .rTaggedPair => do
    let (ta, pa) ← derefPair h a
    let (tb, pb) ← derefPair h b
    pure (if ta < tb then .lt else if ta > tb then .gt else cmpWordRaw pa pb)
  | .rTuple arity => do
    let wa ← derefTuple h arity a
    let wb ← derefTuple h arity b
    pure (cmpWordList wa wb)
  | .rGenericVal k => do
    let pa ← derefGeneric h k a
    let pb ← derefGeneric h k b
    pure (cmpPayloadGeneric pa pb)
/-- Deterministic FNV-1a-style mixing helper for key hashing. -/
def mixHash (acc x : Nat) : Nat :=
  ((acc * 16777619) + x + 1) % 4294967296
def hashNatList (bs : List Nat) : Nat :=
  bs.foldl mixHash 2166136261
def hashWordRaw (acc : Nat) : WordVal → Nat
  | .wScalar z => mixHash acc z.natAbs
  | .wPtr a    => mixHash acc a
def hashWordList (ws : List WordVal) : Nat :=
  ws.foldl hashWordRaw 2166136261
def hashPayloadGeneric : HeapPayload → Nat
  | .pStr bs          => hashNatList bs
  | .pArr ws          => hashWordList ws
  | .pBox ws          => hashWordList ws
  | .pBoxBig ws       => hashWordList ws
  | .pPair t v        => hashWordRaw (mixHash 2166136261 t) v
  | .pMapNode _ _ k v => hashWordRaw (hashWordRaw 2166136261 k) v
/-- Memory-checked key hashing (`safeKeyHash`): dereferences `S1RcHdr` and key payload
    according to `rep`, faulting on any kind mismatch, scalar deref, or arity OOB. -/
def safeKeyHash (h : Heap) (rep : KeyReprTag) (k : WordVal) : ExecResult Nat :=
  match rep with
  | .rScalar =>
    match k with
    | .wScalar z => .ok (mixHash 2166136261 z.natAbs)
    | .wPtr addr => .error (.segfaultPtrAsScalar addr)
  | .rStr => do
    let bs ← derefStr h k
    pure (hashNatList bs)
  | .rTaggedPair => do
    let (tag, pv) ← derefPair h k
    pure (hashWordRaw (mixHash 2166136261 tag) pv)
  | .rTuple arity => do
    let ws ← derefTuple h arity k
    pure (hashWordList ws)
  | .rGenericVal hk => do
    let p ← derefGeneric h hk k
    pure (hashPayloadGeneric p)
/-- Memory-checked Perceus `s1_drop_elem(w, isRc)`: if `isRc = true`, dereferences `S1RcHdr`
    at `w`, faulting with `segfaultRcDropScalar` if `w` is an unboxed scalar integer! -/
def safeWordRcDrop (h : Heap) (isRc : Bool) (w : WordVal) : ExecResult Unit :=
  if !isRc then .ok ()
  else
    match w with
    | .wScalar z => .error (.segfaultRcDropScalar z)
    | .wPtr addr =>
      match h addr with
      | none => .error (.segfaultDanglingPtr addr)
      | some obj =>
        if obj.hdr.rc == 0 then .error (.segfaultDanglingPtr addr)
        else .ok ()
/-! --- Dereference Safety Lemmas --- -/
theorem derefStr_ok {h : Heap} {w : WordVal} (hm : WordMatchesRepr h .rStr w) :
    ∃ bs, derefStr h w = .ok bs := by
  cases w with
  | wScalar _ => simp [WordMatchesRepr] at hm
  | wPtr addr =>
    rcases hm with ⟨obj, bs, haddr, hrc, hkind, hpay⟩
    refine ⟨bs, ?_⟩
    have hrc0 : (obj.hdr.rc == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp [derefStr, haddr, hrc0, hkind, hpay]
theorem derefPair_ok {h : Heap} {w : WordVal} (hm : WordMatchesRepr h .rTaggedPair w) :
    ∃ tag pv, derefPair h w = .ok (tag, pv) := by
  cases w with
  | wScalar _ => simp [WordMatchesRepr] at hm
  | wPtr addr =>
    rcases hm with ⟨obj, tag, pv, haddr, hrc, hkind, hpay⟩
    refine ⟨tag, pv, ?_⟩
    have hrc0 : (obj.hdr.rc == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp [derefPair, haddr, hrc0, hkind, hpay]
theorem derefTuple_ok {h : Heap} {n : Nat} {w : WordVal}
    (hm : WordMatchesRepr h (.rTuple n) w) :
    ∃ ws, derefTuple h n w = .ok ws := by
  cases w with
  | wScalar _ => simp [WordMatchesRepr] at hm
  | wPtr addr =>
    rcases hm with ⟨_, obj, ws, haddr, hrc, hkp, hlen⟩
    have hrc0 : (obj.hdr.rc == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    have hnotlt : ¬ (ws.length < n) := by omega
    rcases hkp with ⟨hkind, hpay⟩ | ⟨hkind, hpay⟩
    · refine ⟨ws.take n, ?_⟩
      simp [derefTuple, haddr, hrc0, hkind, hpay, hnotlt]
    · refine ⟨ws.take n, ?_⟩
      simp [derefTuple, haddr, hrc0, hkind, hpay, hnotlt]
theorem derefGeneric_ok {h : Heap} {k : S1HdrKind} {w : WordVal}
    (hm : WordMatchesRepr h (.rGenericVal k) w) :
    ∃ p, derefGeneric h k w = .ok p := by
  cases w with
  | wScalar _ => simp [WordMatchesRepr] at hm
  | wPtr addr =>
    rcases hm with ⟨obj, haddr, hrc, hkind⟩
    refine ⟨obj.payload, ?_⟩
    have hrc0 : (obj.hdr.rc == 0) = false := by
      simp [beq_eq_false_iff_ne]; omega
    simp [derefGeneric, haddr, hrc0, hkind]
/-- **Key Comparison Safety Theorem**: whenever both keys `a` and `b` satisfy
    `WordMatchesRepr h rep`, `safeKeyCmp h rep a b` NEVER segfaults! -/
theorem safeKeyCmp_no_fault {h : Heap} {rep : KeyReprTag} {a b : WordVal}
    (ha : WordMatchesRepr h rep a) (hb : WordMatchesRepr h rep b) :
    ∃ ord, safeKeyCmp h rep a b = .ok ord := by
  cases rep with
  | rScalar =>
    cases a <;> cases b <;> simp [WordMatchesRepr] at ha hb
    exact ⟨cmpInt _ _, rfl⟩
  | rStr =>
    rcases derefStr_ok ha with ⟨ba, hba⟩
    rcases derefStr_ok hb with ⟨bb, hbb⟩
    exact ⟨cmpNatList ba bb, by simp [safeKeyCmp, bind, Except.bind, hba, hbb, pure, Except.pure]⟩
  | rTaggedPair =>
    rcases derefPair_ok ha with ⟨ta, pa, hpa⟩
    rcases derefPair_ok hb with ⟨tb, pb, hpb⟩
    exact ⟨if ta < tb then .lt else if ta > tb then .gt else cmpWordRaw pa pb,
           by simp [safeKeyCmp, bind, Except.bind, hpa, hpb, pure, Except.pure]⟩
  | rTuple n =>
    rcases derefTuple_ok ha with ⟨wa, hwa⟩
    rcases derefTuple_ok hb with ⟨wb, hwb⟩
    exact ⟨cmpWordList wa wb, by simp [safeKeyCmp, bind, Except.bind, hwa, hwb, pure, Except.pure]⟩
  | rGenericVal k =>
    rcases derefGeneric_ok ha with ⟨pa, hpa⟩
    rcases derefGeneric_ok hb with ⟨pb, hpb⟩
    exact ⟨cmpPayloadGeneric pa pb,
           by simp [safeKeyCmp, bind, Except.bind, hpa, hpb, pure, Except.pure]⟩
/-- **Key Comparison Reflexivity**: comparing any well-formed key against itself succeeds with `.eq`. -/
theorem safeKeyCmp_refl {h : Heap} {rep : KeyReprTag} {a : WordVal}
    (ha : WordMatchesRepr h rep a) :
    safeKeyCmp h rep a a = .ok .eq := by
  cases rep with
  | rScalar =>
    cases a <;> simp [WordMatchesRepr] at ha
    simp [safeKeyCmp, cmpInt]
  | rStr =>
    rcases derefStr_ok ha with ⟨ba, hba⟩
    simp [safeKeyCmp, bind, Except.bind, hba, pure, Except.pure, cmpNatList_refl]
  | rTaggedPair =>
    rcases derefPair_ok ha with ⟨ta, pa, hpa⟩
    simp [safeKeyCmp, bind, Except.bind, hpa, pure, Except.pure, cmpWordRaw_refl]
  | rTuple n =>
    rcases derefTuple_ok ha with ⟨wa, hwa⟩
    simp [safeKeyCmp, bind, Except.bind, hwa, pure, Except.pure, cmpWordList_refl]
  | rGenericVal k =>
    rcases derefGeneric_ok ha with ⟨pa, hpa⟩
    simp [safeKeyCmp, bind, Except.bind, hpa, pure, Except.pure, cmpPayloadGeneric_refl]
/-- **Key Hashing Safety Theorem**: whenever `k` satisfies `WordMatchesRepr h rep`,
    `safeKeyHash h rep k` NEVER segfaults! -/
theorem safeKeyHash_no_fault {h : Heap} {rep : KeyReprTag} {k : WordVal}
    (hk : WordMatchesRepr h rep k) :
    ∃ hv, safeKeyHash h rep k = .ok hv := by
  cases rep with
  | rScalar =>
    cases k <;> simp [WordMatchesRepr] at hk
    exact ⟨_, rfl⟩
  | rStr =>
    rcases derefStr_ok hk with ⟨bs, hbs⟩
    exact ⟨hashNatList bs, by simp [safeKeyHash, bind, Except.bind, hbs, pure, Except.pure]⟩
  | rTaggedPair =>
    rcases derefPair_ok hk with ⟨tag, pv, hp⟩
    exact ⟨hashWordRaw (mixHash 2166136261 tag) pv,
           by simp [safeKeyHash, bind, Except.bind, hp, pure, Except.pure]⟩
  | rTuple n =>
    rcases derefTuple_ok hk with ⟨ws, hws⟩
    exact ⟨hashWordList ws, by simp [safeKeyHash, bind, Except.bind, hws, pure, Except.pure]⟩
  | rGenericVal hkKind =>
    rcases derefGeneric_ok hk with ⟨p, hp⟩
    exact ⟨hashPayloadGeneric p, by simp [safeKeyHash, bind, Except.bind, hp, pure, Except.pure]⟩
/-- **Perceus Key RC Drop Safety Theorem**: dropping a key word under `rep.isRc` NEVER segfaults
    when `WordMatchesRepr h rep k` holds! -/
theorem safeWordRcDrop_key_no_fault {h : Heap} {rep : KeyReprTag} {k : WordVal}
    (hk : WordMatchesRepr h rep k) :
    safeWordRcDrop h rep.isRc k = .ok () := by
  cases rep with
  | rScalar => simp [KeyReprTag.isRc, safeWordRcDrop]
  | rStr =>
    cases k with
    | wScalar _ => simp [WordMatchesRepr] at hk
    | wPtr addr =>
      rcases hk with ⟨obj, _, haddr, hrc, _, _⟩
      have hrc0 : (obj.hdr.rc == 0) = false := by simp [beq_eq_false_iff_ne]; omega
      simp [KeyReprTag.isRc, safeWordRcDrop, haddr, hrc0]
  | rTaggedPair =>
    cases k with
    | wScalar _ => simp [WordMatchesRepr] at hk
    | wPtr addr =>
      rcases hk with ⟨obj, _, _, haddr, hrc, _, _⟩
      have hrc0 : (obj.hdr.rc == 0) = false := by simp [beq_eq_false_iff_ne]; omega
      simp [KeyReprTag.isRc, safeWordRcDrop, haddr, hrc0]
  | rTuple n =>
    cases k with
    | wScalar _ => simp [WordMatchesRepr] at hk
    | wPtr addr =>
      rcases hk with ⟨_, obj, _, haddr, hrc, _, _⟩
      have hrc0 : (obj.hdr.rc == 0) = false := by simp [beq_eq_false_iff_ne]; omega
      simp [KeyReprTag.isRc, safeWordRcDrop, haddr, hrc0]
  | rGenericVal _ =>
    cases k with
    | wScalar _ => simp [WordMatchesRepr] at hk
    | wPtr addr =>
      rcases hk with ⟨obj, haddr, hrc, _⟩
      have hrc0 : (obj.hdr.rc == 0) = false := by simp [beq_eq_false_iff_ne]; omega
      simp [KeyReprTag.isRc, safeWordRcDrop, haddr, hrc0]
/-- **Perceus Value RC Drop Safety Theorem**: dropping a value word under `vRc` NEVER segfaults
    when `ValWordMatchesRc h vRc v` holds! -/
theorem safeWordRcDrop_val_no_fault {h : Heap} {vRc : Bool} {v : WordVal}
    (hv : ValWordMatchesRc h vRc v) :
    safeWordRcDrop h vRc v = .ok () := by
  cases vRc with
  | false => simp [safeWordRcDrop]
  | true =>
    rcases hv with ⟨addr, obj, rfl, haddr, hrc⟩
    have hrc0 : (obj.hdr.rc == 0) = false := by simp [beq_eq_false_iff_ne]; omega
    simp [safeWordRcDrop, haddr, hrc0]

/-! ============================================================================
    PART 4: PERSISTENT PERCEUS AVL TREE, ROTATIONS, & HOMOGENEITY PRESERVATION
    ============================================================================ -/
/-- Persistent AVL tree mirroring `S1MapNode` (`rt_shim.c:817-821`) used for both `Map` and `Set`. -/
inductive AvlTree where
  | empty
  | node (height size : Nat) (keyRc valRc : Bool) (key val : WordVal) (left right : AvlTree)
  deriving DecidableEq, Repr
def AvlTree.height : AvlTree → Nat
  | .empty => 0
  | .node h _ _ _ _ _ _ _ => h
def AvlTree.size : AvlTree → Nat
  | .empty => 0
  | .node _ s _ _ _ _ _ _ => s
/-- Smart node constructor computing exact AVL height and subtree size (`s1_m_make` / `s1_m_fix`). -/
def mkNode (keyRc valRc : Bool) (k v : WordVal) (l r : AvlTree) : AvlTree :=
  .node (1 + max l.height r.height) (1 + l.size + r.size) keyRc valRc k v l r
/-- AVL right rotation (`s1_m_rot_r_owned`, `rt_shim.c:7161-7168`). -/
def avlRotRight : AvlTree → AvlTree
  | .node _ _ kr vr k v (.node _ _ lkr lvr lk lv ll lr) r =>
    mkNode lkr lvr lk lv ll (mkNode kr vr k v lr r)
  | t => t
/-- AVL left rotation (`s1_m_rot_l_owned`, `rt_shim.c:7170-7177`). -/
def avlRotLeft : AvlTree → AvlTree
  | .node _ _ kr vr k v l (.node _ _ rkr rvr rk rv rl rr) =>
    mkNode rkr rvr rk rv (mkNode kr vr k v l rl) rr
  | t => t
/-- AVL single/double rebalance (`s1_m_balance_owned`, `rt_shim.c:7180-7196`). -/
def avlBalance (keyRc valRc : Bool) (k v : WordVal) (l r : AvlTree) : AvlTree :=
  if l.height > r.height + 1 then
    match l with
    | .node _ _ lkr lvr lk lv ll lr =>
      if lr.height > ll.height then
        avlRotRight (mkNode keyRc valRc k v (avlRotLeft (.node l.height l.size lkr lvr lk lv ll lr)) r)
      else
        avlRotRight (mkNode keyRc valRc k v l r)
    | .empty => mkNode keyRc valRc k v l r
  else if r.height > l.height + 1 then
    match r with
    | .node _ _ rkr rvr rk rv rl rr =>
      if rl.height > rr.height then
        avlRotLeft (mkNode keyRc valRc k v l (avlRotRight (.node r.height r.size rkr rvr rk rv rl rr)))
      else
        avlRotLeft (mkNode keyRc valRc k v l r)
    | .empty => mkNode keyRc valRc k v l r
  else
    mkNode keyRc valRc k v l r
/-- **Core AVL Key Homogeneity Invariant**:
    Every node in `t` carries a key `k` matching `WordMatchesRepr h rep k` AND has
    `keyRc = rep.isRc` (so `S1MapNode` header `aux bit 0` agrees with `rep`). -/
def AvlKeyHomogeneous (h : Heap) (rep : KeyReprTag) : AvlTree → Prop
  | .empty => True
  | .node _ _ keyRc _ k _ l r =>
    WordMatchesRepr h rep k ∧
    keyRc = rep.isRc ∧
    AvlKeyHomogeneous h rep l ∧
    AvlKeyHomogeneous h rep r
/-- **Core AVL Value RC Consistency Invariant**:
    Every node in `t` has `valRc = vRc` and its stored value satisfies `ValWordMatchesRc h vRc v`. -/
def AvlValRcConsistent (h : Heap) (vRc : Bool) : AvlTree → Prop
  | .empty => True
  | .node _ _ _ valRc _ v l r =>
    valRc = vRc ∧
    ValWordMatchesRc h vRc v ∧
    AvlValRcConsistent h vRc l ∧
    AvlValRcConsistent h vRc r
/-! --- Rotation & Rebalance Preservation Lemmas --- -/
theorem mkNode_homog {h : Heap} {rep : KeyReprTag} {kr vr : Bool} {k v : WordVal} {l r : AvlTree}
    (hk : WordMatchesRepr h rep k) (hkr : kr = rep.isRc)
    (hl : AvlKeyHomogeneous h rep l) (hr : AvlKeyHomogeneous h rep r) :
    AvlKeyHomogeneous h rep (mkNode kr vr k v l r) :=
  ⟨hk, hkr, hl, hr⟩
theorem mkNode_valRc {h : Heap} {vRc kr vr : Bool} {k v : WordVal} {l r : AvlTree}
    (hvr : vr = vRc) (hv : ValWordMatchesRc h vRc v)
    (hl : AvlValRcConsistent h vRc l) (hr : AvlValRcConsistent h vRc r) :
    AvlValRcConsistent h vRc (mkNode kr vr k v l r) :=
  ⟨hvr, hv, hl, hr⟩
theorem avlRotRight_preserves_homog {h : Heap} {rep : KeyReprTag} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t) :
    AvlKeyHomogeneous h rep (avlRotRight t) := by
  cases t with
  | empty => trivial
  | node _ _ kr vr k v l r =>
    cases l with
    | empty => exact ht
    | node _ _ lkr lvr lk lv ll lr =>
      rcases ht with ⟨hk, hkr, ⟨hlk, hlkr, hll, hlr⟩, hr⟩
      exact ⟨hlk, hlkr, hll, ⟨hk, hkr, hlr, hr⟩⟩
theorem avlRotLeft_preserves_homog {h : Heap} {rep : KeyReprTag} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t) :
    AvlKeyHomogeneous h rep (avlRotLeft t) := by
  cases t with
  | empty => trivial
  | node _ _ kr vr k v l r =>
    cases r with
    | empty => exact ht
    | node _ _ rkr rvr rk rv rl rr =>
      rcases ht with ⟨hk, hkr, hl, ⟨hrk, hrkr, hrl, hrr⟩⟩
      exact ⟨hrk, hrkr, ⟨hk, hkr, hl, hrl⟩, hrr⟩
theorem avlBalance_preserves_homog {h : Heap} {rep : KeyReprTag}
    {kr vr : Bool} {k v : WordVal} {l r : AvlTree}
    (hk : WordMatchesRepr h rep k) (hkr : kr = rep.isRc)
    (hl : AvlKeyHomogeneous h rep l) (hr : AvlKeyHomogeneous h rep r) :
    AvlKeyHomogeneous h rep (avlBalance kr vr k v l r) := by
  unfold avlBalance
  by_cases hL : l.height > r.height + 1
  · simp only [hL, ↓reduceIte]
    cases l with
    | empty => exact mkNode_homog hk hkr hl hr
    | node lh ls lkr lvr lk lv ll lr =>
      dsimp only
      by_cases hLR : lr.height > ll.height
      · simp only [hLR, ↓reduceIte]
        exact avlRotRight_preserves_homog
          (mkNode_homog hk hkr (avlRotLeft_preserves_homog hl) hr)
      · simp only [hLR, ↓reduceIte]
        exact avlRotRight_preserves_homog (mkNode_homog hk hkr hl hr)
  · simp only [hL, ↓reduceIte]
    by_cases hR : r.height > l.height + 1
    · simp only [hR, ↓reduceIte]
      cases r with
      | empty => exact mkNode_homog hk hkr hl hr
      | node rh rs rkr rvr rk rv rl rr =>
        dsimp only
        by_cases hRL : rl.height > rr.height
        · simp only [hRL, ↓reduceIte]
          exact avlRotLeft_preserves_homog
            (mkNode_homog hk hkr hl (avlRotRight_preserves_homog hr))
        · simp only [hRL, ↓reduceIte]
          exact avlRotLeft_preserves_homog (mkNode_homog hk hkr hl hr)
    · simp only [hR, ↓reduceIte]
      exact mkNode_homog hk hkr hl hr
theorem avlRotRight_preserves_valRc {h : Heap} {vRc : Bool} {t : AvlTree}
    (ht : AvlValRcConsistent h vRc t) :
    AvlValRcConsistent h vRc (avlRotRight t) := by
  cases t with
  | empty => trivial
  | node _ _ kr vr k v l r =>
    cases l with
    | empty => exact ht
    | node _ _ lkr lvr lk lv ll lr =>
      rcases ht with ⟨hvr, hv, ⟨hlvr, hlv, hll, hlr⟩, hr⟩
      exact ⟨hlvr, hlv, hll, ⟨hvr, hv, hlr, hr⟩⟩
theorem avlRotLeft_preserves_valRc {h : Heap} {vRc : Bool} {t : AvlTree}
    (ht : AvlValRcConsistent h vRc t) :
    AvlValRcConsistent h vRc (avlRotLeft t) := by
  cases t with
  | empty => trivial
  | node _ _ kr vr k v l r =>
    cases r with
    | empty => exact ht
    | node _ _ rkr rvr rk rv rl rr =>
      rcases ht with ⟨hvr, hv, hl, ⟨hrvr, hrv, hrl, hrr⟩⟩
      exact ⟨hrvr, hrv, ⟨hvr, hv, hl, hrl⟩, hrr⟩
theorem avlBalance_preserves_valRc {h : Heap} {vRc kr vr : Bool}
    {k v : WordVal} {l r : AvlTree}
    (hvr : vr = vRc) (hv : ValWordMatchesRc h vRc v)
    (hl : AvlValRcConsistent h vRc l) (hr : AvlValRcConsistent h vRc r) :
    AvlValRcConsistent h vRc (avlBalance kr vr k v l r) := by
  unfold avlBalance
  by_cases hL : l.height > r.height + 1
  · simp only [hL, ↓reduceIte]
    cases l with
    | empty => exact mkNode_valRc hvr hv hl hr
    | node lh ls lkr lvr lk lv ll lr =>
      dsimp only
      by_cases hLR : lr.height > ll.height
      · simp only [hLR, ↓reduceIte]
        exact avlRotRight_preserves_valRc
          (mkNode_valRc hvr hv (avlRotLeft_preserves_valRc hl) hr)
      · simp only [hLR, ↓reduceIte]
        exact avlRotRight_preserves_valRc (mkNode_valRc hvr hv hl hr)
  · simp only [hL, ↓reduceIte]
    by_cases hR : r.height > l.height + 1
    · simp only [hR, ↓reduceIte]
      cases r with
      | empty => exact mkNode_valRc hvr hv hl hr
      | node rh rs rkr rvr rk rv rl rr =>
        dsimp only
        by_cases hRL : rl.height > rr.height
        · simp only [hRL, ↓reduceIte]
          exact avlRotLeft_preserves_valRc
            (mkNode_valRc hvr hv hl (avlRotRight_preserves_valRc hr))
        · simp only [hRL, ↓reduceIte]
          exact avlRotLeft_preserves_valRc (mkNode_valRc hvr hv hl hr)
    · simp only [hR, ↓reduceIte]
      exact mkNode_valRc hvr hv hl hr
/-! --- Executable AVL Operations (`insert`, `contains`, `lookup`, `hashAllKeys`, `dropAll`) --- -/
/-- Memory-checked AVL insertion (`s1_map_set_rc` / `s1_m_insert_owned` / `s1_m_insert_fast`). -/
def avlInsert (h : Heap) (rep : KeyReprTag) (vRc : Bool) (k v : WordVal) :
    AvlTree → ExecResult AvlTree
  | .empty => .ok (mkNode rep.isRc vRc k v .empty .empty)
  | .node _ _ kr vr nk nv l r => do
    let ord ← safeKeyCmp h rep k nk
    match ord with
    | .eq => .ok (mkNode kr vr nk v l r)
    | .lt => do
      let l' ← avlInsert h rep vRc k v l
      .ok (avlBalance kr vr nk nv l' r)
    | .gt => do
      let r' ← avlInsert h rep vRc k v r
      .ok (avlBalance kr vr nk nv l r')
/-- Memory-checked AVL membership test (`s1_map_contains` / `s1_set_contains`). -/
def avlContains (h : Heap) (rep : KeyReprTag) (k : WordVal) : AvlTree → ExecResult Bool
  | .empty => .ok false
  | .node _ _ _ _ nk _ l r => do
    let ord ← safeKeyCmp h rep k nk
    match ord with
    | .eq => .ok true
    | .lt => avlContains h rep k l
    | .gt => avlContains h rep k r
/-- Memory-checked AVL lookup (`s1_map_get`). -/
def avlLookup (h : Heap) (rep : KeyReprTag) (k : WordVal) : AvlTree → ExecResult (Option WordVal)
  | .empty => .ok none
  | .node _ _ _ _ nk nv l r => do
    let ord ← safeKeyCmp h rep k nk
    match ord with
    | .eq => .ok (some nv)
    | .lt => avlLookup h rep k l
    | .gt => avlLookup h rep k r
/-- Memory-checked AVL key-hashing traversal (e.g. rehash / equality / digest over all nodes). -/
def avlHashAllKeys (h : Heap) (rep : KeyReprTag) : AvlTree → ExecResult (List Nat)
  | .empty => .ok []
  | .node _ _ _ _ nk _ l r => do
    let hl ← avlHashAllKeys h rep l
    let hk ← safeKeyHash h rep nk
    let hr ← avlHashAllKeys h rep r
    .ok (hl ++ [hk] ++ hr)
/-- Memory-checked Perceus AVL teardown (`s1_rc_drop` on every `S1MapNode`, checking `key_rc`
    and `val_rc` stored in each node's `S1RcHdr.aux`). -/
def avlDropAll (h : Heap) : AvlTree → ExecResult Unit
  | .empty => .ok ()
  | .node _ _ kr vr nk nv l r => do
    let _ ← safeWordRcDrop h kr nk
    let _ ← safeWordRcDrop h vr nv
    let _ ← avlDropAll h l
    avlDropAll h r
/-! --- Universal AVL Soundness & Preservation Theorems --- -/
/-- **AVL Insert Soundness & Homogeneity Preservation**:
    Inserting a key `k` matching `rep` into a `rep`-homogeneous AVL tree NEVER segfaults
    and ALWAYS produces a `rep`-homogeneous AVL tree (also preserving `AvlValRcConsistent`). -/
theorem avlInsert_sound {h : Heap} {rep : KeyReprTag} {vRc : Bool} {k v : WordVal} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t)
    (hvTree : AvlValRcConsistent h vRc t)
    (hk : WordMatchesRepr h rep k)
    (hv : ValWordMatchesRc h vRc v) :
    ∃ t', avlInsert h rep vRc k v t = .ok t' ∧
          AvlKeyHomogeneous h rep t' ∧
          AvlValRcConsistent h vRc t' := by
  induction t with
  | empty =>
    refine ⟨mkNode rep.isRc vRc k v .empty .empty, rfl, ?_, ?_⟩
    · exact mkNode_homog hk rfl trivial trivial
    · exact mkNode_valRc rfl hv trivial trivial
  | node _ _ kr vr nk nv l r ihl ihr =>
    rcases ht with ⟨hnk, hkr, hl, hr⟩
    rcases hvTree with ⟨hvr, hnv, hvl, hvrTree⟩
    rcases safeKeyCmp_no_fault hk hnk with ⟨ord, hcmp⟩
    cases ord with
    | eq =>
      refine ⟨mkNode kr vr nk v l r, ?_, ?_, ?_⟩
      · simp [avlInsert, bind, Except.bind, hcmp]
      · exact mkNode_homog hnk hkr hl hr
      · exact mkNode_valRc hvr hv hvl hvrTree
    | lt =>
      rcases ihl hl hvl with ⟨l', hl'eq, hl'hom, hl'val⟩
      refine ⟨avlBalance kr vr nk nv l' r, ?_, ?_, ?_⟩
      · simp [avlInsert, bind, Except.bind, hcmp, hl'eq]
      · exact avlBalance_preserves_homog hnk hkr hl'hom hr
      · exact avlBalance_preserves_valRc hvr hnv hl'val hvrTree
    | gt =>
      rcases ihr hr hvrTree with ⟨r', hr'eq, hr'hom, hr'val⟩
      refine ⟨avlBalance kr vr nk nv l r', ?_, ?_, ?_⟩
      · simp [avlInsert, bind, Except.bind, hcmp, hr'eq]
      · exact avlBalance_preserves_homog hnk hkr hl hr'hom
      · exact avlBalance_preserves_valRc hvr hnv hvl hr'val
/-- **AVL Contains Soundness**: `avlContains` NEVER segfaults on a `rep`-homogeneous tree. -/
theorem avlContains_sound {h : Heap} {rep : KeyReprTag} {k : WordVal} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t)
    (hk : WordMatchesRepr h rep k) :
    ∃ b, avlContains h rep k t = .ok b := by
  induction t with
  | empty => exact ⟨false, rfl⟩
  | node _ _ _ _ nk _ l r ihl ihr =>
    rcases ht with ⟨hnk, _, hl, hr⟩
    rcases safeKeyCmp_no_fault hk hnk with ⟨ord, hcmp⟩
    cases ord with
    | eq => exact ⟨true, by simp [avlContains, bind, Except.bind, hcmp]⟩
    | lt =>
      rcases ihl hl with ⟨b, hb⟩
      exact ⟨b, by simp [avlContains, bind, Except.bind, hcmp, hb]⟩
    | gt =>
      rcases ihr hr with ⟨b, hb⟩
      exact ⟨b, by simp [avlContains, bind, Except.bind, hcmp, hb]⟩
/-- **AVL Lookup Soundness**: `avlLookup` NEVER segfaults on a `rep`-homogeneous tree. -/
theorem avlLookup_sound {h : Heap} {rep : KeyReprTag} {k : WordVal} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t)
    (hk : WordMatchesRepr h rep k) :
    ∃ res, avlLookup h rep k t = .ok res := by
  induction t with
  | empty => exact ⟨none, rfl⟩
  | node _ _ _ _ nk nv l r ihl ihr =>
    rcases ht with ⟨hnk, _, hl, hr⟩
    rcases safeKeyCmp_no_fault hk hnk with ⟨ord, hcmp⟩
    cases ord with
    | eq => exact ⟨some nv, by simp [avlLookup, bind, Except.bind, hcmp]⟩
    | lt =>
      rcases ihl hl with ⟨res, hres⟩
      exact ⟨res, by simp [avlLookup, bind, Except.bind, hcmp, hres]⟩
    | gt =>
      rcases ihr hr with ⟨res, hres⟩
      exact ⟨res, by simp [avlLookup, bind, Except.bind, hcmp, hres]⟩
/-- **AVL Full-Tree Hashing Soundness**: hashing every key in a `rep`-homogeneous AVL tree
    NEVER segfaults! -/
theorem avlHashAllKeys_sound {h : Heap} {rep : KeyReprTag} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t) :
    ∃ hs, avlHashAllKeys h rep t = .ok hs := by
  induction t with
  | empty => exact ⟨[], rfl⟩
  | node _ _ _ _ nk _ l r ihl ihr =>
    rcases ht with ⟨hnk, _, hl, hr⟩
    rcases ihl hl with ⟨hLeft, hEqL⟩
    rcases safeKeyHash_no_fault hnk with ⟨hkVal, hEqK⟩
    rcases ihr hr with ⟨hRight, hEqR⟩
    exact ⟨hLeft ++ [hkVal] ++ hRight,
           by simp [avlHashAllKeys, bind, Except.bind, hEqL, hEqK, hEqR]⟩
/-- **Perceus AVL Teardown Soundness**: dropping every node in a homogeneous AVL tree
    NEVER dereferences a scalar as an `S1RcHdr*` and NEVER segfaults! -/
theorem avlDropAll_sound {h : Heap} {rep : KeyReprTag} {vRc : Bool} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t)
    (hv : AvlValRcConsistent h vRc t) :
    avlDropAll h t = .ok () := by
  induction t with
  | empty => rfl
  | node _ _ kr vr nk nv l r ihl ihr =>
    rcases ht with ⟨hnk, hkr, hl, hr⟩
    rcases hv with ⟨hvr, hnv, hvl, hvrTree⟩
    subst hkr
    subst hvr
    have hdk := safeWordRcDrop_key_no_fault hnk
    have hdv := safeWordRcDrop_val_no_fault hnv
    have hdl := ihl hl hvl
    have hdr := ihr hr hvrTree
    simp [avlDropAll, bind, Except.bind, hdk, hdv, hdl, hdr]

/-! ============================================================================
    PART 5: S33 `Set(..)` AND `Map(..)` CONSTRUCTOR HOMOGENEITY CHECKER & SOUNDNESS
    ============================================================================ -/
/-- A single element argument passed to `Set(e_0, ..., e_{n-1})`. -/
structure SetCtorArg where
  elemTy  : S1Type
  elemVal : WordVal
  deriving Repr
/-- A single `(k, v)` pair argument passed to `Map((k_0, v_0), ..., (k_{n-1}, v_{n-1}))`. -/
structure MapCtorArg where
  keyTy  : S1Type
  valTy  : S1Type
  keyVal : WordVal
  valVal : WordVal
  deriving Repr
/-- Static compile-time diagnostics emitted by the S33 homogeneity checker. -/
inductive S33CheckErr where
  | unclassifiedKeyType (ty : S1Type)
  | heterogeneousKeyRepr (expected actual : KeyReprTag)
  | heterogeneousValRc (expected actual : Bool)
  deriving Repr
/-- Checks that every type in `rest` classifies to the exact same `KeyReprTag` `expected`. -/
def checkAllKeyReprEq (expected : KeyReprTag) : List S1Type → Except S33CheckErr Unit
  | [] => .ok ()
  | ty :: rest =>
    match classifyKeyRepr ty with
    | none => .error (.unclassifiedKeyType ty)
    | some actual =>
      if actual == expected then checkAllKeyReprEq expected rest
      else .error (.heterogeneousKeyRepr expected actual)
/-- Unifies a list of key/element types into a single common `KeyReprTag` (`none` for empty). -/
def unifyKeyReprList : List S1Type → Except S33CheckErr (Option KeyReprTag)
  | [] => .ok none
  | ty :: rest =>
    match classifyKeyRepr ty with
    | none => .error (.unclassifiedKeyType ty)
    | some rep0 => do
      let _ ← checkAllKeyReprEq rep0 rest
      .ok (some rep0)
/-- Checks that every value type in `rest` has the exact same Perceus RC bit `expectedRc`. -/
def checkAllValRcEq (expectedRc : Bool) : List S1Type → Except S33CheckErr Unit
  | [] => .ok ()
  | ty :: rest =>
    let actualRc := wordIsRc ty
    if actualRc == expectedRc then checkAllValRcEq expectedRc rest
    else .error (.heterogeneousValRc expectedRc actualRc)
/-- Unifies value RC bits across a list of `Map(..)` value types (`none` for empty). -/
def unifyValRcList : List S1Type → Except S33CheckErr (Option Bool)
  | [] => .ok none
  | ty :: rest =>
    let rc0 := wordIsRc ty
    do
      let _ ← checkAllValRcEq rc0 rest
      .ok (some rc0)
/-- S33 compile-time homogeneity checker for `Set(e_0, ..., e_{n-1})`. -/
def checkSetCtor (args : List SetCtorArg) : Except S33CheckErr (Option KeyReprTag) :=
  unifyKeyReprList (args.map (·.elemTy))
/-- S33 compile-time homogeneity checker for `Map((k_0, v_0), ..., (k_{n-1}, v_{n-1}))`. -/
def checkMapCtor (args : List MapCtorArg) : Except S33CheckErr (Option (KeyReprTag × Bool)) :=
  match args with
  | [] => .ok none
  | _ :: _ => do
    let kOpt ← unifyKeyReprList (args.map (·.keyTy))
    let vOpt ← unifyValRcList (args.map (·.valTy))
    match kOpt, vOpt with
    | some rep, some vRc => .ok (some (rep, vRc))
    | _, _ => .ok none
/-- Static-to-runtime type soundness precondition for a single `Set` argument:
    whenever `classifyKeyRepr arg.elemTy = some rep`, its runtime word `arg.elemVal`
    matches `WordMatchesRepr h rep`. -/
def SetArgWellTyped (h : Heap) (arg : SetCtorArg) : Prop :=
  ∀ rep, classifyKeyRepr arg.elemTy = some rep → WordMatchesRepr h rep arg.elemVal
/-- Static-to-runtime type soundness precondition for a single `Map` argument:
    its key word matches its classified key representation AND its value word matches
    `ValWordMatchesRc h (wordIsRc arg.valTy)`. -/
def MapArgWellTyped (h : Heap) (arg : MapCtorArg) : Prop :=
  (∀ rep, classifyKeyRepr arg.keyTy = some rep → WordMatchesRepr h rep arg.keyVal) ∧
  ValWordMatchesRc h (wordIsRc arg.valTy) arg.valVal
/-! --- Checker Soundness Lemmas --- -/
theorem checkAllKeyReprEq_sound {expected : KeyReprTag} {tys : List S1Type}
    (hok : checkAllKeyReprEq expected tys = .ok ()) :
    ∀ ty ∈ tys, classifyKeyRepr ty = some expected := by
  induction tys with
  | nil => intro _ hmem; cases hmem
  | cons ty rest ih =>
    intro t ht
    simp only [checkAllKeyReprEq] at hok
    cases hc : classifyKeyRepr ty with
    | none => simp [hc] at hok
    | some actual =>
      simp only [hc] at hok
      split at hok
      · rename_i heq
        have hact : actual = expected := by simpa using heq
        subst hact
        cases ht with
        | head => exact hc
        | tail _ hmem => exact ih hok t hmem
      · simp at hok
theorem unifyKeyReprList_some_all {tys : List S1Type} {rep : KeyReprTag}
    (hok : unifyKeyReprList tys = .ok (some rep)) :
    ∀ ty ∈ tys, classifyKeyRepr ty = some rep := by
  cases tys with
  | nil => simp [unifyKeyReprList] at hok
  | cons ty rest =>
    simp only [unifyKeyReprList] at hok
    cases hc : classifyKeyRepr ty with
    | none => simp [hc] at hok
    | some rep0 =>
      simp only [hc, bind, Except.bind] at hok
      cases hchk : checkAllKeyReprEq rep0 rest with
      | error e => simp [hchk] at hok
      | ok u =>
        simp only [hchk] at hok
        injection hok with hOpt
        injection hOpt with hRep
        subst hRep
        intro t ht
        cases ht with
        | head => exact hc
        | tail _ hmem => exact checkAllKeyReprEq_sound hchk t hmem
theorem checkAllValRcEq_sound {expectedRc : Bool} {tys : List S1Type}
    (hok : checkAllValRcEq expectedRc tys = .ok ()) :
    ∀ ty ∈ tys, wordIsRc ty = expectedRc := by
  induction tys with
  | nil => intro _ hmem; cases hmem
  | cons ty rest ih =>
    intro t ht
    simp only [checkAllValRcEq] at hok
    split at hok
    · rename_i heq
      have hact : wordIsRc ty = expectedRc := by simpa using heq
      cases ht with
      | head => exact hact
      | tail _ hmem => exact ih hok t hmem
    · simp at hok
theorem unifyValRcList_some_all {tys : List S1Type} {vRc : Bool}
    (hok : unifyValRcList tys = .ok (some vRc)) :
    ∀ ty ∈ tys, wordIsRc ty = vRc := by
  cases tys with
  | nil => simp [unifyValRcList] at hok
  | cons ty rest =>
    simp only [unifyValRcList, bind, Except.bind] at hok
    cases hchk : checkAllValRcEq (wordIsRc ty) rest with
    | error e => simp [hchk] at hok
    | ok u =>
      simp only [hchk] at hok
      injection hok with hOpt
      injection hOpt with hEq
      subst hEq
      intro t ht
      cases ht with
      | head => rfl
      | tail _ hmem => exact checkAllValRcEq_sound hchk t hmem
/-! --- Executable Reference Evaluators (S33 Checked vs Pre-S33 Unchecked) --- -/
/-- Inserts a list of `Set` arguments sequentially using ONE unified `KeyReprTag` `rep`
    (with dummy scalar value `1`, `vRc = false`, matching `lower_set_ctor`). -/
def foldSetInsertHomog (h : Heap) (rep : KeyReprTag) :
    List SetCtorArg → AvlTree → ExecResult AvlTree
  | [], t => .ok t
  | a :: rest, t => do
    let t' ← avlInsert h rep false a.elemVal (.wScalar 1) t
    foldSetInsertHomog h rep rest t'
/-- Inserts a list of `Map` arguments sequentially using ONE unified `(rep, vRc)`. -/
def foldMapInsertHomog (h : Heap) (rep : KeyReprTag) (vRc : Bool) :
    List MapCtorArg → AvlTree → ExecResult AvlTree
  | [], t => .ok t
  | a :: rest, t => do
    let t' ← avlInsert h rep vRc a.keyVal a.valVal t
    foldMapInsertHomog h rep vRc rest t'
/-- Combined outcome of compile-time S33 checking + runtime AVL construction. -/
inductive CtorOutcome (α : Type) where
  | compileErr (e : S33CheckErr)
  | runtimeFault (f : FaultKind)
  | success (val : α)
  deriving Repr
/-- S33-checked `Set(..)` constructor: rejects heterogeneous keys at compile time;
    otherwise builds the AVL tree using the single unified `KeyReprTag`. -/
def evalSetCtorChecked (h : Heap) (args : List SetCtorArg) :
    CtorOutcome (Option KeyReprTag × AvlTree) :=
  match checkSetCtor args with
  | .error e => .compileErr e
  | .ok none => .success (none, .empty)
  | .ok (some rep) =>
    match foldSetInsertHomog h rep args .empty with
    | .error f => .runtimeFault f
    | .ok t    => .success (some rep, t)
/-- S33-checked `Map(..)` constructor: rejects heterogeneous keys or mixed value RC bits at
    compile time; otherwise builds the AVL tree using the unified `(rep, vRc)`. -/
def evalMapCtorChecked (h : Heap) (args : List MapCtorArg) :
    CtorOutcome (Option (KeyReprTag × Bool) × AvlTree) :=
  match checkMapCtor args with
  | .error e => .compileErr e
  | .ok none => .success (none, .empty)
  | .ok (some (rep, vRc)) =>
    match foldMapInsertHomog h rep vRc args .empty with
    | .error f => .runtimeFault f
    | .ok t    => .success (some (rep, vRc), t)
/-- Pre-S33 UNCHECKED `Set(..)` lowering (`lower_builtins_ext.zed:151-178` BEFORE S33):
    computes `classifyKeyRepr(a.elemTy)` independently per element and inserts into the SAME
    AVL tree without verifying homogeneity! -/
def evalSetCtorUnchecked (h : Heap) : List SetCtorArg → AvlTree → ExecResult AvlTree
  | [], t => .ok t
  | a :: rest, t =>
    let rep := (classifyKeyRepr a.elemTy).getD .rScalar
    do
      let t' ← avlInsert h rep false a.elemVal (.wScalar 1) t
      evalSetCtorUnchecked h rest t'
/-- Pre-S33 UNCHECKED `Map(..)` lowering (`lower_builtins_ext.zed:120-148` BEFORE S33):
    computes key representation and value RC bit independently per pair without unifying! -/
def evalMapCtorUnchecked (h : Heap) : List MapCtorArg → AvlTree → ExecResult AvlTree
  | [], t => .ok t
  | a :: rest, t =>
    let rep := (classifyKeyRepr a.keyTy).getD .rScalar
    let vRc := wordIsRc a.valTy
    do
      let t' ← avlInsert h rep vRc a.keyVal a.valVal t
      evalMapCtorUnchecked h rest t'
/-! --- Fold Preservation Lemmas --- -/
theorem foldSetInsertHomog_sound {h : Heap} {rep : KeyReprTag}
    {args : List SetCtorArg} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t)
    (hvTree : AvlValRcConsistent h false t)
    (hArgs : ∀ a ∈ args, WordMatchesRepr h rep a.elemVal) :
    ∃ t', foldSetInsertHomog h rep args t = .ok t' ∧
          AvlKeyHomogeneous h rep t' ∧
          AvlValRcConsistent h false t' := by
  induction args generalizing t with
  | nil => exact ⟨t, rfl, ht, hvTree⟩
  | cons a rest ih =>
    have ha : WordMatchesRepr h rep a.elemVal := hArgs a (List.Mem.head _)
    have hrest : ∀ b ∈ rest, WordMatchesRepr h rep b.elemVal :=
      fun b hb => hArgs b (List.Mem.tail _ hb)
    rcases avlInsert_sound (v := .wScalar 1) ht hvTree ha trivial with ⟨t1, h1eq, h1hom, h1val⟩
    rcases ih h1hom h1val hrest with ⟨t2, h2eq, h2hom, h2val⟩
    exact ⟨t2, by simp [foldSetInsertHomog, bind, Except.bind, h1eq, h2eq], h2hom, h2val⟩
theorem foldMapInsertHomog_sound {h : Heap} {rep : KeyReprTag} {vRc : Bool}
    {args : List MapCtorArg} {t : AvlTree}
    (ht : AvlKeyHomogeneous h rep t)
    (hvTree : AvlValRcConsistent h vRc t)
    (hArgs : ∀ a ∈ args, WordMatchesRepr h rep a.keyVal ∧ ValWordMatchesRc h vRc a.valVal) :
    ∃ t', foldMapInsertHomog h rep vRc args t = .ok t' ∧
          AvlKeyHomogeneous h rep t' ∧
          AvlValRcConsistent h vRc t' := by
  induction args generalizing t with
  | nil => exact ⟨t, rfl, ht, hvTree⟩
  | cons a rest ih =>
    have ha := hArgs a (List.Mem.head _)
    have hrest : ∀ b ∈ rest, WordMatchesRepr h rep b.keyVal ∧ ValWordMatchesRc h vRc b.valVal :=
      fun b hb => hArgs b (List.Mem.tail _ hb)
    rcases avlInsert_sound ht hvTree ha.1 ha.2 with ⟨t1, h1eq, h1hom, h1val⟩
    rcases ih h1hom h1val hrest with ⟨t2, h2eq, h2hom, h2val⟩
    exact ⟨t2, by simp [foldMapInsertHomog, bind, Except.bind, h1eq, h2eq], h2hom, h2val⟩
/-! --- MAIN UNIVERSAL SOUNDNESS THEOREMS --- -/
/-- **Main Theorem 1 (`evalSetCtorChecked_sound`)**:
    For ANY `Set(e_0, ..., e_{n-1})` constructor whose arguments are statically well-typed in `h`:
    if S33 homogeneity checking accepts with unified representation tag `rep`, then:
    1. `evalSetCtorChecked h args` succeeds without ANY runtime segfault, returning `(some rep, t)`,
    2. Every node in `t` satisfies `AvlKeyHomogeneous h rep t` (every stored key matches `rep`
       and its `S1RcHdr.kind` + `key_rc` bit),
    3. Every subsequent AVL `contains`, `lookup`, `insert` (for any key matching `rep`), full-tree
       key hashing (`avlHashAllKeys`), and Perceus teardown (`avlDropAll`) is 100% segfault-free! -/
theorem evalSetCtorChecked_sound {h : Heap} {args : List SetCtorArg} {rep : KeyReprTag}
    (hTyped : ∀ a ∈ args, SetArgWellTyped h a)
    (hCheck : checkSetCtor args = .ok (some rep)) :
    ∃ t, evalSetCtorChecked h args = .success (some rep, t) ∧
         AvlKeyHomogeneous h rep t ∧
         AvlValRcConsistent h false t ∧
         (∀ k, WordMatchesRepr h rep k →
           (∃ b, avlContains h rep k t = .ok b) ∧
           (∃ r, avlLookup h rep k t = .ok r) ∧
           (∃ t', avlInsert h rep false k (.wScalar 1) t = .ok t' ∧
                  AvlKeyHomogeneous h rep t')) ∧
         (∃ hs, avlHashAllKeys h rep t = .ok hs) ∧
         avlDropAll h t = .ok () := by
  have hAllCls : ∀ ty ∈ args.map (·.elemTy), classifyKeyRepr ty = some rep :=
    unifyKeyReprList_some_all hCheck
  have hAllMatch : ∀ a ∈ args, WordMatchesRepr h rep a.elemVal := by
    intro a ha
    have hmem : a.elemTy ∈ args.map (·.elemTy) := List.mem_map_of_mem ha
    exact hTyped a ha rep (hAllCls a.elemTy hmem)
  rcases foldSetInsertHomog_sound (t := .empty) trivial trivial hAllMatch with
    ⟨t, hFold, hHom, hVal⟩
  refine ⟨t, ?_, hHom, hVal, ?_, avlHashAllKeys_sound hHom, avlDropAll_sound hHom hVal⟩
  · simp [evalSetCtorChecked, hCheck, hFold]
  · intro k hk
    refine ⟨avlContains_sound hHom hk, avlLookup_sound hHom hk, ?_⟩
    rcases avlInsert_sound hHom hVal hk trivial with ⟨t', ht'eq, ht'hom, _⟩
    exact ⟨t', ht'eq, ht'hom⟩
/-- **Main Theorem 2 (`evalMapCtorChecked_sound`)**:
    For ANY `Map((k_0, v_0), ..., (k_{n-1}, v_{n-1}))` constructor whose pair arguments are
    statically well-typed in `h`: if S33 homogeneity checking accepts with unified `(rep, vRc)`,
    then:
    1. `evalMapCtorChecked h args` succeeds without ANY runtime segfault, returning
       `(some (rep, vRc), t)`,
    2. Every node in `t` satisfies `AvlKeyHomogeneous h rep t` AND `AvlValRcConsistent h vRc t`,
    3. Every subsequent AVL `contains`, `lookup`, `insert` (for any key matching `rep` and value
       matching `vRc`), full-tree key hashing (`avlHashAllKeys`), and Perceus teardown
       (`avlDropAll`) is 100% segfault-free! -/
theorem evalMapCtorChecked_sound {h : Heap} {args : List MapCtorArg}
    {rep : KeyReprTag} {vRc : Bool}
    (hTyped : ∀ a ∈ args, MapArgWellTyped h a)
    (hCheck : checkMapCtor args = .ok (some (rep, vRc))) :
    ∃ t, evalMapCtorChecked h args = .success (some (rep, vRc), t) ∧
         AvlKeyHomogeneous h rep t ∧
         AvlValRcConsistent h vRc t ∧
         (∀ k v, WordMatchesRepr h rep k → ValWordMatchesRc h vRc v →
           (∃ b, avlContains h rep k t = .ok b) ∧
           (∃ r, avlLookup h rep k t = .ok r) ∧
           (∃ t', avlInsert h rep vRc k v t = .ok t' ∧
                  AvlKeyHomogeneous h rep t' ∧
                  AvlValRcConsistent h vRc t')) ∧
         (∃ hs, avlHashAllKeys h rep t = .ok hs) ∧
         avlDropAll h t = .ok () := by
  cases args with
  | nil => simp [checkMapCtor] at hCheck
  | cons a0 rest =>
    have hCheckOrig := hCheck
    simp only [checkMapCtor, bind, Except.bind, List.map_cons] at hCheck
    cases hkU : unifyKeyReprList (a0.keyTy :: rest.map (·.keyTy)) with
    | error e => simp [hkU] at hCheck
    | ok kOpt =>
      simp only [hkU] at hCheck
      cases hvU : unifyValRcList (a0.valTy :: rest.map (·.valTy)) with
      | error e => simp [hvU] at hCheck
      | ok vOpt =>
        simp only [hvU] at hCheck
        cases kOpt with
        | none => simp at hCheck
        | some rep0 =>
          cases vOpt with
          | none => simp at hCheck
          | some vRc0 =>
            injection hCheck with hOpt
            injection hOpt with hPair
            injection hPair with hRepEq hVrcEq
            subst hRepEq
            subst hVrcEq
            have hAllCls : ∀ ty ∈ a0.keyTy :: rest.map (·.keyTy), classifyKeyRepr ty = some rep0 :=
              unifyKeyReprList_some_all hkU
            have hAllVRc : ∀ ty ∈ a0.valTy :: rest.map (·.valTy), wordIsRc ty = vRc0 :=
              unifyValRcList_some_all hvU
            have hAllMatch : ∀ a ∈ a0 :: rest,
                WordMatchesRepr h rep0 a.keyVal ∧ ValWordMatchesRc h vRc0 a.valVal := by
              intro a ha
              have hkMem : a.keyTy ∈ a0.keyTy :: rest.map (·.keyTy) := by
                simpa [List.map_cons] using List.mem_map_of_mem (f := (·.keyTy)) ha
              have hvMem : a.valTy ∈ a0.valTy :: rest.map (·.valTy) := by
                simpa [List.map_cons] using List.mem_map_of_mem (f := (·.valTy)) ha
              have hWT := hTyped a ha
              refine ⟨hWT.1 rep0 (hAllCls a.keyTy hkMem), ?_⟩
              have hvEq := hAllVRc a.valTy hvMem
              rw [← hvEq]
              exact hWT.2
            rcases foldMapInsertHomog_sound (t := .empty) trivial trivial hAllMatch with
              ⟨t, hFold, hHom, hVal⟩
            refine ⟨t, ?_, hHom, hVal, ?_, avlHashAllKeys_sound hHom, avlDropAll_sound hHom hVal⟩
            · simp [evalMapCtorChecked, hCheckOrig, hFold]
            · intro k v hk hv
              exact ⟨avlContains_sound hHom hk, avlLookup_sound hHom hk,
                     avlInsert_sound hHom hVal hk hv⟩
/-- **Main Theorem 3 (`empty_set_map_ctor_sound`)**:
    Empty `Set()` and `Map()` produce `.empty`, which vacuously satisfies `AvlKeyHomogeneous`
    and `AvlValRcConsistent` for ANY subsequent unified representation tag `(rep, vRc)`. -/
theorem empty_set_map_ctor_sound (h : Heap) (rep : KeyReprTag) (vRc : Bool) :
    evalSetCtorChecked h [] = .success (none, .empty) ∧
    evalMapCtorChecked h [] = .success (none, .empty) ∧
    AvlKeyHomogeneous h rep .empty ∧
    AvlValRcConsistent h vRc .empty ∧
    avlDropAll h .empty = .ok () ∧
    avlHashAllKeys h rep .empty = .ok [] := by
  refine ⟨rfl, rfl, trivial, trivial, rfl, rfl⟩
/-- **Master Unified S33 Soundness Theorem (`master_s33_homogeneous_set_map_ctor_sound`)**:
    Combines:
    1. `Set(..)` constructor homogeneity soundness & segfault-free AVL operations,
    2. `Map(..)` constructor homogeneity soundness (key repr + value RC) & segfault-free AVL ops,
    3. Empty `Set()` / `Map()` vacuous polymorphism,
    4. Exact `s1_map_key_kind` and `wordIsRc` agreement for every classified `KeyReprTag`,
    5. Exact `S1RcHdr` bitfield pack/unpack round-trip consistency! -/
theorem master_s33_homogeneous_set_map_ctor_sound :
    (∀ (h : Heap) (args : List SetCtorArg) (rep : KeyReprTag),
      (∀ a ∈ args, SetArgWellTyped h a) →
      checkSetCtor args = .ok (some rep) →
      ∃ t, evalSetCtorChecked h args = .success (some rep, t) ∧
           AvlKeyHomogeneous h rep t ∧
           avlDropAll h t = .ok ()) ∧
    (∀ (h : Heap) (args : List MapCtorArg) (rep : KeyReprTag) (vRc : Bool),
      (∀ a ∈ args, MapArgWellTyped h a) →
      checkMapCtor args = .ok (some (rep, vRc)) →
      ∃ t, evalMapCtorChecked h args = .success (some (rep, vRc), t) ∧
           AvlKeyHomogeneous h rep t ∧
           AvlValRcConsistent h vRc t ∧
           avlDropAll h t = .ok ()) ∧
    (∀ (ty : S1Type) (rep : KeyReprTag),
      classifyKeyRepr ty = some rep →
      mapKeyKind ty = rep.kkind ∧ wordIsRc ty = rep.isRc) ∧
    (∀ (k : S1HdrKind) (aux hi48 : Nat),
      aux < 8192 →
      unpackKindNat (packMeta k aux hi48) = k.toNat ∧
      unpackAux (packMeta k aux hi48) = aux ∧
      unpackHi48 (packMeta k aux hi48) = hi48) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h args rep hT hC
    rcases evalSetCtorChecked_sound hT hC with ⟨t, hev, hhom, _, _, _, hdrop⟩
    exact ⟨t, hev, hhom, hdrop⟩
  · intro h args rep vRc hT hC
    rcases evalMapCtorChecked_sound hT hC with ⟨t, hev, hhom, hval, _, _, hdrop⟩
    exact ⟨t, hev, hhom, hval, hdrop⟩
  · intro ty rep hc
    exact ⟨classifyKeyRepr_kkind_agree hc, classifyKeyRepr_rc_agree hc⟩
  · intro k aux hi48 haux
    exact ⟨unpackKindNat_packMeta k aux hi48,
           unpackAux_packMeta k aux hi48 haux,
           unpackHi48_packMeta k aux hi48⟩

/-! ============================================================================
    PART 6: CONCRETE POSITIVE CONTROLS & ADVERSARIAL NEGATIVE-CONTROL THEOREMS
    ============================================================================ -/
/-- Representative runtime heap containing live objects across all relevant `S1HdrKind`s:
    - `100` : `S1_KIND_STR` `"alpha"` (`[97, 108, 112, 104, 97]`)
    - `101` : `S1_KIND_STR` `"beta"` (`[98, 101, 116, 97]`)
    - `102` : `S1_KIND_STR` `"gamma"` (`[103, 97, 109, 109, 97]`)
    - `200` : `S1_KIND_PAIR` `#ok(7)` (`tag = 11`, `payload = .wScalar 7`)
    - `300` : `S1_KIND_BOX` 2-tuple `(1, 2)` (`aux = 2`)
    - `301` : `S1_KIND_BOX` 2-tuple `(3, 4)` (`aux = 2`)
    - `302` : `S1_KIND_BOX` 3-tuple `(1, 2, 3)` (`aux = 3`)
    - `400` : `S1_KIND_ARR` `[1, 2]` -/
def sampleHeap : Heap
  | 100 => some { hdr := { rc := 1, kind := .kStr, aux := 0, hi48 := 0 },
                  payload := .pStr [97, 108, 112, 104, 97] }
  | 101 => some { hdr := { rc := 1, kind := .kStr, aux := 0, hi48 := 0 },
                  payload := .pStr [98, 101, 116, 97] }
  | 102 => some { hdr := { rc := 1, kind := .kStr, aux := 0, hi48 := 0 },
                  payload := .pStr [103, 97, 109, 109, 97] }
  | 200 => some { hdr := { rc := 1, kind := .kPair, aux := 0, hi48 := 0 },
                  payload := .pPair 11 (.wScalar 7) }
  | 300 => some { hdr := { rc := 1, kind := .kBox, aux := 2, hi48 := 0 },
                  payload := .pBox [.wScalar 1, .wScalar 2] }
  | 301 => some { hdr := { rc := 1, kind := .kBox, aux := 2, hi48 := 0 },
                  payload := .pBox [.wScalar 3, .wScalar 4] }
  | 302 => some { hdr := { rc := 1, kind := .kBox, aux := 3, hi48 := 0 },
                  payload := .pBox [.wScalar 1, .wScalar 2, .wScalar 3] }
  | 400 => some { hdr := { rc := 1, kind := .kArr, aux := 0, hi48 := 0 },
                  payload := .pArr [.wScalar 1, .wScalar 2] }
  | _   => none
/-- **Positive Control 1 (`pos_homogeneous_int_set`)**:
    `Set(10, 5, 20)` unifies to `.rScalar`, builds a balanced 3-node AVL tree, answers
    `contains(10) = true`, `contains(5) = true`, `contains(99) = false`, hashes all 3 keys,
    and drops cleanly with zero faults! -/
theorem pos_homogeneous_int_set :
    let args : List SetCtorArg :=
      [ { elemTy := .intTy, elemVal := .wScalar 10 },
        { elemTy := .intTy, elemVal := .wScalar 5 },
        { elemTy := .intTy, elemVal := .wScalar 20 } ]
    checkSetCtor args = .ok (some .rScalar) ∧
    (match evalSetCtorChecked sampleHeap args with
     | .success (some .rScalar, t) =>
       t.size = 3 ∧
       avlContains sampleHeap .rScalar (.wScalar 10) t = .ok true ∧
       avlContains sampleHeap .rScalar (.wScalar 5) t = .ok true ∧
       avlContains sampleHeap .rScalar (.wScalar 99) t = .ok false ∧
       (match avlHashAllKeys sampleHeap .rScalar t with
        | .ok hs => hs.length = 3
        | .error _ => False) ∧
       avlDropAll sampleHeap t = .ok ()
     | _ => False) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
/-- **Positive Control 2 (`pos_homogeneous_str_map`)**:
    `Map(("alpha", 1), ("beta", 2), ("gamma", 3))` unifies to `(.rStr, false)`, looks up
    `"beta"` -> `some 2`, hashes all 3 `S1_KIND_STR` keys, and drops cleanly! -/
theorem pos_homogeneous_str_map :
    let args : List MapCtorArg :=
      [ { keyTy := .strTy, valTy := .intTy, keyVal := .wPtr 100, valVal := .wScalar 1 },
        { keyTy := .strTy, valTy := .intTy, keyVal := .wPtr 101, valVal := .wScalar 2 },
        { keyTy := .strTy, valTy := .intTy, keyVal := .wPtr 102, valVal := .wScalar 3 } ]
    checkMapCtor args = .ok (some (.rStr, false)) ∧
    (match evalMapCtorChecked sampleHeap args with
     | .success (some (.rStr, false), t) =>
       t.size = 3 ∧
       avlLookup sampleHeap .rStr (.wPtr 101) t = .ok (some (.wScalar 2)) ∧
       avlContains sampleHeap .rStr (.wPtr 100) t = .ok true ∧
       (match avlHashAllKeys sampleHeap .rStr t with
        | .ok hs => hs.length = 3
        | .error _ => False) ∧
       avlDropAll sampleHeap t = .ok ()
     | _ => False) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
/-- **Positive Control 3 (`pos_homogeneous_tuple2_set`)**:
    `Set((1, 2), (3, 4))` unifies to `.rTuple 2`, matching `S1_KIND_BOX` with exact arity 2,
    supports membership queries, hashing, and Perceus teardown with zero faults! -/
theorem pos_homogeneous_tuple2_set :
    let t2 := S1Type.tupleTy [.intTy, .intTy]
    let args : List SetCtorArg :=
      [ { elemTy := t2, elemVal := .wPtr 300 },
        { elemTy := t2, elemVal := .wPtr 301 } ]
    checkSetCtor args = .ok (some (.rTuple 2)) ∧
    (match evalSetCtorChecked sampleHeap args with
     | .success (some (.rTuple 2), t) =>
       t.size = 2 ∧
       avlContains sampleHeap (.rTuple 2) (.wPtr 300) t = .ok true ∧
       avlContains sampleHeap (.rTuple 2) (.wPtr 301) t = .ok true ∧
       avlDropAll sampleHeap t = .ok ()
     | _ => False) := by
  refine ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
/-- **Negative Control 1 (`neg_mixed_int_then_str_set_segfault`)**:
    `Set(1, "alpha")` — mixed `int` and `str` keys:
    1. Pre-S33 unchecked lowering inserts scalar `1` as root, then inserts `"alpha"` with
       `kkind = 1` (`rStr`), dereferencing `1` as an `S1_KIND_STR*` -> **SEGFAULT**
       (`.error (.segfaultScalarDeref 1 .rStr)`)!
    2. S33 rejects at compile time with `.compileErr (.heterogeneousKeyRepr .rScalar .rStr)`! -/
theorem neg_mixed_int_then_str_set_segfault :
    let args : List SetCtorArg :=
      [ { elemTy := .intTy, elemVal := .wScalar 1 },
        { elemTy := .strTy, elemVal := .wPtr 100 } ]
    evalSetCtorUnchecked sampleHeap args .empty = .error (.segfaultScalarDeref 1 .rStr) ∧
    evalSetCtorChecked sampleHeap args =
      .compileErr (.heterogeneousKeyRepr .rScalar .rStr) := by
  exact ⟨rfl, rfl⟩
/-- **Negative Control 2 (`neg_mixed_str_then_int_map_segfault`)**:
    `Map(("alpha", 1), (42, 2))` — mixed `str` then `int` keys:
    1. Pre-S33 unchecked lowering inserts `"alpha"` (`wPtr 100`) as root, then inserts `42`
       with `kkind = 0` (`rScalar`), colliding pointer `100` as a raw scalar ->
       `.error (.segfaultPtrAsScalar 100)`!
    2. S33 rejects at compile time with `.compileErr (.heterogeneousKeyRepr .rStr .rScalar)`! -/
theorem neg_mixed_str_then_int_map_segfault :
    let args : List MapCtorArg :=
      [ { keyTy := .strTy, valTy := .intTy, keyVal := .wPtr 100, valVal := .wScalar 1 },
        { keyTy := .intTy, valTy := .intTy, keyVal := .wScalar 42, valVal := .wScalar 2 } ]
    evalMapCtorUnchecked sampleHeap args .empty = .error (.segfaultPtrAsScalar 100) ∧
    evalMapCtorChecked sampleHeap args =
      .compileErr (.heterogeneousKeyRepr .rStr .rScalar) := by
  exact ⟨rfl, rfl⟩
/-- **Negative Control 3 (`neg_mixed_str_then_pair_set_segfault`)**:
    `Set("alpha", #ok(7))` — mixed `S1_KIND_STR` and `S1_KIND_PAIR`:
    1. Pre-S33 unchecked lowering inserts `"alpha"` (`S1_KIND_STR` at 100), then inserts `#ok(7)`
       with `rTaggedPair`, dereferencing address `100` expecting `S1_KIND_PAIR` ->
       `.error (.segfaultHdrKindMismatch 100 .kPair .kStr)`!
    2. S33 rejects at compile time with `.compileErr (.heterogeneousKeyRepr .rStr .rTaggedPair)`! -/
theorem neg_mixed_str_then_pair_set_segfault :
    let args : List SetCtorArg :=
      [ { elemTy := .strTy, elemVal := .wPtr 100 },
        { elemTy := .atomValTy 10 .intTy, elemVal := .wPtr 200 } ]
    evalSetCtorUnchecked sampleHeap args .empty =
      .error (.segfaultHdrKindMismatch 100 .kPair .kStr) ∧
    evalSetCtorChecked sampleHeap args =
      .compileErr (.heterogeneousKeyRepr .rStr .rTaggedPair) := by
  exact ⟨rfl, rfl⟩
/-- **Negative Control 4 (`neg_mixed_tuple2_then_tuple3_map_segfault`)**:
    `Map(((1, 2), 10), ((1, 2, 3), 20))` — mixed 2-tuple and 3-tuple keys:
    1. Pre-S33 unchecked lowering inserts 2-tuple at `300`, then inserts 3-tuple with `kkind = 3`,
       reading word slot 2 out-of-bounds on 2-word `S1_KIND_BOX` `300` ->
       `.error (.segfaultTupleArityOob 300 3 2)`!
    2. S33 rejects at compile time with
       `.compileErr (.heterogeneousKeyRepr (.rTuple 2) (.rTuple 3))`! -/
theorem neg_mixed_tuple2_then_tuple3_map_segfault :
    let t2 := S1Type.tupleTy [.intTy, .intTy]
    let t3 := S1Type.tupleTy [.intTy, .intTy, .intTy]
    let args : List MapCtorArg :=
      [ { keyTy := t2, valTy := .intTy, keyVal := .wPtr 300, valVal := .wScalar 10 },
        { keyTy := t3, valTy := .intTy, keyVal := .wPtr 302, valVal := .wScalar 20 } ]
    evalMapCtorUnchecked sampleHeap args .empty =
      .error (.segfaultTupleArityOob 300 3 2) ∧
    evalMapCtorChecked sampleHeap args =
      .compileErr (.heterogeneousKeyRepr (.rTuple 2) (.rTuple 3)) := by
  exact ⟨rfl, rfl⟩
/-- **Negative Control 5 (`neg_mixed_array_then_str_set_segfault`)**:
    `Set([1, 2], "alpha")` — mixed `S1_KIND_ARR` (`kkind = -1`) and `S1_KIND_STR` (`kkind = 1`):
    1. Pre-S33 unchecked lowering inserts `[1, 2]` (`S1_KIND_ARR` at `400`), then inserts `"alpha"`
       with `rStr`, dereferencing `400` expecting `S1_KIND_STR` ->
       `.error (.segfaultHdrKindMismatch 400 .kStr .kArr)`!
    2. S33 rejects at compile time with
       `.compileErr (.heterogeneousKeyRepr (.rGenericVal .kArr) .rStr)`! -/
theorem neg_mixed_array_then_str_set_segfault :
    let args : List SetCtorArg :=
      [ { elemTy := .arrayTy .intTy, elemVal := .wPtr 400 },
        { elemTy := .strTy, elemVal := .wPtr 100 } ]
    evalSetCtorUnchecked sampleHeap args .empty =
      .error (.segfaultHdrKindMismatch 400 .kStr .kArr) ∧
    evalSetCtorChecked sampleHeap args =
      .compileErr (.heterogeneousKeyRepr (.rGenericVal .kArr) .rStr) := by
  exact ⟨rfl, rfl⟩
/-- **Negative Control 6 (`neg_any_key_rejected_by_s33`)**:
    `Set(x : #any)` — an unclassified `#any` key cannot guarantee `S1RcHdr` kind agreement;
    S33 strictly refuses it at compile time with `.compileErr (.unclassifiedKeyType .anyTy)`! -/
theorem neg_any_key_rejected_by_s33 :
    let args : List SetCtorArg :=
      [ { elemTy := .anyTy, elemVal := .wPtr 100 } ]
    evalSetCtorChecked sampleHeap args = .compileErr (.unclassifiedKeyType .anyTy) := rfl
/-- **Negative Control 7 (`neg_mixed_map_val_rc_rejected_by_s33`)**:
    `Map((1, "alpha"), (2, 99))` — keys are homogeneous (`rScalar`), but values mix RC `str`
    (`val_rc = true`) and non-RC `int` (`val_rc = false`). If an unchecked map shares `val_rc = true`
    across nodes on Perceus drop, dropping scalar `99` faults with `.segfaultRcDropScalar 99`!
    S33 rejects mixed value RC bits at compile time with
    `.compileErr (.heterogeneousValRc true false)`! -/
theorem neg_mixed_map_val_rc_rejected_by_s33 :
    let args : List MapCtorArg :=
      [ { keyTy := .intTy, valTy := .strTy, keyVal := .wScalar 1, valVal := .wPtr 100 },
        { keyTy := .intTy, valTy := .intTy, keyVal := .wScalar 2, valVal := .wScalar 99 } ]
    safeWordRcDrop sampleHeap true (.wScalar 99) = .error (.segfaultRcDropScalar 99) ∧
    evalMapCtorChecked sampleHeap args =
      .compileErr (.heterogeneousValRc true false) := by
  exact ⟨rfl, rfl⟩

/-! ============================================================================
    PART 7: ZERO-TRUST VERIFICATION AUDIT (`#print axioms`)
    ============================================================================ -/
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.S1HdrKind.decodeNat_toNat
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.unpackKindNat_packMeta
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.unpackAux_packMeta
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.unpackHi48_packMeta
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.classifyKeyRepr_kkind_agree
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.classifyKeyRepr_rc_agree
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.checkWordRepr_iff
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.safeKeyCmp_no_fault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.safeKeyCmp_refl
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.safeKeyHash_no_fault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.safeWordRcDrop_key_no_fault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.avlBalance_preserves_homog
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.avlInsert_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.avlContains_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.avlLookup_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.avlHashAllKeys_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.avlDropAll_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.evalSetCtorChecked_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.evalMapCtorChecked_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.empty_set_map_ctor_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.master_s33_homogeneous_set_map_ctor_sound
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.pos_homogeneous_int_set
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.pos_homogeneous_str_map
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.pos_homogeneous_tuple2_set
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_mixed_int_then_str_set_segfault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_mixed_str_then_int_map_segfault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_mixed_str_then_pair_set_segfault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_mixed_tuple2_then_tuple3_map_segfault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_mixed_array_then_str_set_segfault
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_any_key_rejected_by_s33
#print axioms ZedVerify.Stage1S33HomogeneousSetMapCtorSound.neg_mixed_map_val_rc_rejected_by_s33

end ZedVerify.Stage1S33HomogeneousSetMapCtorSound
