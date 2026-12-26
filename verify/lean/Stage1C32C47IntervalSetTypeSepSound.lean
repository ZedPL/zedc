/-
Stage1C32C47IntervalSetTypeSepSound.lean
========================================
Formal Lean 4.36.0 mechanization of CLAUDE_AUDIT C32 & C47 for the Zed Stage 1
self-hosted compiler and runtime shim:

  1. Static Type Separation (C32 / C47):
     `IntervalSet` (`#iset`, `S1Type.tISet`) is a first-class static type
     strictly distinct from `Set(T)` (`#set(ety)`, `S1Type.tSet ety`).
     Matches `const_map.zed` (`interval_set_s1_type() -> S1Type = #iset`) and
     `lower_box.zed` (`s1_map_key_kind(#iset) = -1`).

  2. Static Mixed-Union / Mixed-Algebra Rejection (C32):
     `lower_set_alg_checked` in `lower_builtins_ext.zed` tracks SSA origins
     (`vreg_is_iset_origin` up to 8 hops, `vreg_is_set_origin`) and rejects any
     `union` / `intersect` / `diff` mixing `#iset` and `#set` with
     `E_INVALID_OPERATOR`, while preserving `#iset` or `#set(ety)` on
     homogeneous calls.

  3. Structural Value Equality (C47):
     In `rt_shim.c`, `S1_AUX_ISET` values are compared structurally pair-by-pair
     (`s1_val_eq`), independent of heap pointer identity, and are never equal to
     hash-set (`S1_KIND_MAP` / `Set`) values.

  4. RC-Preserving Map/Set Insertion & Teardown (C47):
     In `rt_shim.c`, `s1_map_set_rc` uses `s1_map_key_kind(#iset) = -1` (value
     equality) and the 2-bit `kv_rc` mask (`bit 0` = key RC, `bit 1` = val RC).
     We prove exact reference-count preservation under insert, structural
     key-overwrite (deduplication), arbitrary multi-step sequences, and full
     teardown with zero leaks.

Zero external imports; zero `sorry`, `admit`, `axiom`, `unsafe`, `opaque`,
`partial`, `native_decide`, or `Classical.choice`.
-/

namespace Stage1C32C47IntervalSetTypeSepSound

/-! ## Section 0: Constructive Equality Primitives (Zero `Classical.choice`) -/

def natEq : Nat -> Nat -> Bool
  | 0, 0 => true
  | Nat.succ a, Nat.succ b => natEq a b
  | _, _ => false

theorem natEq_refl (n : Nat) : natEq n n = true := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem natEq_eq : ∀ {a b : Nat}, natEq a b = true -> a = b
  | 0, 0, _ => rfl
  | Nat.succ _, Nat.succ _, h => congrArg Nat.succ (natEq_eq h)
  | 0, Nat.succ _, h => nomatch h
  | Nat.succ _, 0, h => nomatch h

theorem natEq_iff_eq (a b : Nat) : natEq a b = true <-> a = b :=
  ⟨natEq_eq, fun h => h ▸ natEq_refl a⟩

theorem natEq_false_of_ne {a b : Nat} (h : a ≠ b) : natEq a b = false := by
  cases hEq : natEq a b with
  | false => rfl
  | true => exact False.elim (h (natEq_eq hEq))

def intEq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => natEq m n
  | Int.negSucc m, Int.negSucc n => natEq m n
  | _, _ => false

theorem intEq_refl (a : Int) : intEq a a = true := by
  cases a with
  | ofNat m => exact natEq_refl m
  | negSucc m => exact natEq_refl m

theorem intEq_eq {a b : Int} (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (natEq_eq h)
    | negSucc _ => nomatch h
  | negSucc m =>
    cases b with
    | ofNat _ => nomatch h
    | negSucc n => exact congrArg Int.negSucc (natEq_eq h)

theorem intEq_iff_eq (a b : Int) : intEq a b = true <-> a = b :=
  ⟨intEq_eq, fun h => h ▸ intEq_refl a⟩

def intListEq : List Int -> List Int -> Bool
  | [], [] => true
  | x :: xs, y :: ys => intEq x y && intListEq xs ys
  | _, _ => false

theorem intListEq_refl (xs : List Int) : intListEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp [intListEq, intEq_refl, ih]

theorem intListEq_eq : ∀ {xs ys : List Int}, intListEq xs ys = true -> xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [intListEq, Bool.and_eq_true] at h
    have hx := intEq_eq h.1
    have hxs := intListEq_eq h.2
    rw [hx, hxs]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-! ## Section 1: Stage 1 Static Type System (`S1Type`) & Metadata -/

inductive S1Type where
  | tInt
  | tBool
  | tStr
  | tISet
  | tSet (elem : S1Type)
  | tMap (key : S1Type) (val : S1Type)
  | tArr (elem : S1Type)
  | tAny
  deriving Repr

def S1Type.beq : S1Type -> S1Type -> Bool
  | .tInt, .tInt => true
  | .tBool, .tBool => true
  | .tStr, .tStr => true
  | .tISet, .tISet => true
  | .tSet e1, .tSet e2 => S1Type.beq e1 e2
  | .tMap k1 v1, .tMap k2 v2 => S1Type.beq k1 k2 && S1Type.beq v1 v2
  | .tArr e1, .tArr e2 => S1Type.beq e1 e2
  | .tAny, .tAny => true
  | _, _ => false

theorem S1Type.beq_refl (t : S1Type) : S1Type.beq t t = true := by
  induction t with
  | tInt => rfl
  | tBool => rfl
  | tStr => rfl
  | tISet => rfl
  | tSet e ih => exact ih
  | tMap k v ihk ihv => simp [S1Type.beq, ihk, ihv]
  | tArr e ih => exact ih
  | tAny => rfl

theorem S1Type.beq_eq : ∀ {a b : S1Type}, S1Type.beq a b = true -> a = b
  | .tInt, .tInt, _ => rfl
  | .tBool, .tBool, _ => rfl
  | .tStr, .tStr, _ => rfl
  | .tISet, .tISet, _ => rfl
  | .tSet _, .tSet _, h => congrArg S1Type.tSet (S1Type.beq_eq h)
  | .tMap _ _, .tMap _ _, h => by
    simp only [S1Type.beq, Bool.and_eq_true] at h
    have hk := S1Type.beq_eq h.1
    have hv := S1Type.beq_eq h.2
    rw [hk, hv]
  | .tArr _, .tArr _, h => congrArg S1Type.tArr (S1Type.beq_eq h)
  | .tAny, .tAny, _ => rfl
  | .tInt, .tBool, h | .tInt, .tStr, h | .tInt, .tISet, h | .tInt, .tSet _, h
  | .tInt, .tMap _ _, h | .tInt, .tArr _, h | .tInt, .tAny, h
  | .tBool, .tInt, h | .tBool, .tStr, h | .tBool, .tISet, h | .tBool, .tSet _, h
  | .tBool, .tMap _ _, h | .tBool, .tArr _, h | .tBool, .tAny, h
  | .tStr, .tInt, h | .tStr, .tBool, h | .tStr, .tISet, h | .tStr, .tSet _, h
  | .tStr, .tMap _ _, h | .tStr, .tArr _, h | .tStr, .tAny, h
  | .tISet, .tInt, h | .tISet, .tBool, h | .tISet, .tStr, h | .tISet, .tSet _, h
  | .tISet, .tMap _ _, h | .tISet, .tArr _, h | .tISet, .tAny, h
  | .tSet _, .tInt, h | .tSet _, .tBool, h | .tSet _, .tStr, h | .tSet _, .tISet, h
  | .tSet _, .tMap _ _, h | .tSet _, .tArr _, h | .tSet _, .tAny, h
  | .tMap _ _, .tInt, h | .tMap _ _, .tBool, h | .tMap _ _, .tStr, h | .tMap _ _, .tISet, h
  | .tMap _ _, .tSet _, h | .tMap _ _, .tArr _, h | .tMap _ _, .tAny, h
  | .tArr _, .tInt, h | .tArr _, .tBool, h | .tArr _, .tStr, h | .tArr _, .tISet, h
  | .tArr _, .tSet _, h | .tArr _, .tMap _ _, h | .tArr _, .tAny, h
  | .tAny, .tInt, h | .tAny, .tBool, h | .tAny, .tStr, h | .tAny, .tISet, h
  | .tAny, .tSet _, h | .tAny, .tMap _ _, h | .tAny, .tArr _, h => nomatch h

instance : DecidableEq S1Type := fun a b =>
  match h : S1Type.beq a b with
  | true => isTrue (S1Type.beq_eq h)
  | false => isFalse (fun heq => by
      subst heq
      rw [S1Type.beq_refl] at h
      cases h)

/-- Mirrors `s1_ty_is_rc` in Stage 1: heap-allocated types carry RC headers. -/
def s1TyIsRc : S1Type -> Bool
  | .tInt => false
  | .tBool => false
  | .tStr => true
  | .tISet => true
  | .tSet _ => true
  | .tMap _ _ => true
  | .tArr _ => true
  | .tAny => false

/--
Mirrors `s1_map_key_kind(kty)` in `zed/selfhost/stage1_driver/lower_box.zed`:
  * `#int` / `#bool` -> `0` (scalar equality)
  * `#str`           -> `1` (string byte equality)
  * `#iset`          -> `-1` (structural `s1_val_eq` dispatch, NEVER pointer identity!)
  * `#set` / `#map` / `#arr` -> `-1` (structural `s1_val_eq`)
  * `#any`           -> `2` (pointer/tagged fallback)
-/
def s1MapKeyKind : S1Type -> Int
  | .tInt => 0
  | .tBool => 0
  | .tStr => 1
  | .tISet => -1
  | .tSet _ => -1
  | .tMap _ _ => -1
  | .tArr _ => -1
  | .tAny => 2

/-- Mirrors 2-bit `kv_rc` mask passed to `s1_map_set_rc` in `rt_shim.c`. -/
def kvRcMask (kty vty : S1Type) : Nat :=
  (if s1TyIsRc kty then 1 else 0) + (if s1TyIsRc vty then 2 else 0)

def kvRcHasKey (mask : Nat) : Bool := natEq (mask % 2) 1
def kvRcHasVal (mask : Nat) : Bool := natEq ((mask / 2) % 2) 1

theorem iset_ne_set (e : S1Type) : S1Type.tISet ≠ S1Type.tSet e := by
  intro h; cases h

theorem set_ne_iset (e : S1Type) : S1Type.tSet e ≠ S1Type.tISet := by
  intro h; cases h

theorem iset_is_rc : s1TyIsRc S1Type.tISet = true := rfl

theorem iset_key_kind_structural : s1MapKeyKind S1Type.tISet = -1 := rfl

theorem iset_key_kind_ne_ptr_id : s1MapKeyKind S1Type.tISet ≠ 0 ∧ s1MapKeyKind S1Type.tISet ≠ 2 := by
  decide

theorem kvRcMask_iset_key_has_key (vty : S1Type) :
    kvRcHasKey (kvRcMask S1Type.tISet vty) = true := by
  unfold kvRcHasKey kvRcMask
  cases s1TyIsRc vty <;> simp [s1TyIsRc, natEq]

theorem kvRcMask_iset_val_has_val (kty : S1Type) :
    kvRcHasVal (kvRcMask kty S1Type.tISet) = true := by
  unfold kvRcHasVal kvRcMask
  cases s1TyIsRc kty <;> simp [s1TyIsRc, natEq]

theorem kvRcMask_key_iff (kty vty : S1Type) :
    kvRcHasKey (kvRcMask kty vty) = s1TyIsRc kty := by
  unfold kvRcHasKey kvRcMask
  cases hk : s1TyIsRc kty <;> cases hv : s1TyIsRc vty <;> simp [natEq]

theorem kvRcMask_val_iff (kty vty : S1Type) :
    kvRcHasVal (kvRcMask kty vty) = s1TyIsRc vty := by
  unfold kvRcHasVal kvRcMask
  cases hk : s1TyIsRc kty <;> cases hv : s1TyIsRc vty <;> simp [natEq]

/-! ## Section 2: Stage 1 SSA Origin Tracking & Mixed-Algebra Rejection (C32) -/

inductive SetAlgOp where
  | union
  | intersect
  | diff
  deriving Repr, DecidableEq

inductive CheckErr where
  | invalidMixedSetAlg (op : SetAlgOp)
  | invalidNonSetOperand (op : SetAlgOp)
  deriving Repr, DecidableEq

abbrev VReg := Nat

/--
Mirrors the Stage 1 IR instructions inspected by `vreg_is_iset_origin` and
`vreg_is_set_origin` in `zed/selfhost/stage1_driver/lower_builtins_ext.zed`.
-/
inductive IrOrigin where
  | isetFromArr
  | isetEmpty
  | setAlgCall (op : SetAlgOp) (recv : VReg) (arg : VReg)
  | mapSetRc
  | mapSet
  | mapRemove
  | mapMarkDisplay
  | constZero
  | copy (src : VReg)
  | other
  deriving Repr

abbrev IrEnv := List (VReg × IrOrigin)

def lookupOrigin : IrEnv -> VReg -> IrOrigin
  | [], _ => .other
  | (r, orig) :: rest, target =>
    if natEq r target then orig else lookupOrigin rest target

/-- Mirrors `vreg_is_iset_origin` (bounded 8-hop SSA trace). -/
def vregIsISetOriginFuel : Nat -> IrEnv -> VReg -> Bool
  | 0, _, _ => false
  | Nat.succ fuel, env, r =>
    match lookupOrigin env r with
    | .isetFromArr => true
    | .isetEmpty => true
    | .setAlgCall _ recv _ => vregIsISetOriginFuel fuel env recv
    | .copy src => vregIsISetOriginFuel fuel env src
    | _ => false

def vregIsISetOrigin (env : IrEnv) (r : VReg) : Bool :=
  vregIsISetOriginFuel 8 env r

/-- Mirrors `vreg_is_set_origin`. -/
def vregIsSetOrigin (env : IrEnv) (r : VReg) : Bool :=
  match lookupOrigin env r with
  | .mapSetRc => true
  | .mapSet => true
  | .mapRemove => true
  | .mapMarkDisplay => true
  | .constZero => true
  | _ => false

structure TypedVReg where
  reg : VReg
  ty : S1Type
  deriving Repr

inductive RuntimeCallee where
  | isetOp (op : SetAlgOp)
  | setOp (op : SetAlgOp)
  deriving Repr, DecidableEq

structure LoweredCall where
  callee : RuntimeCallee
  retTy : S1Type
  recv : VReg
  arg : VReg
  deriving Repr, DecidableEq

instance : DecidableEq (Except CheckErr LoweredCall) := fun a b =>
  match a, b with
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (congrArg Except.error h)
    else isFalse (fun heq => h (Except.error.inj heq))
  | .ok c1, .ok c2 =>
    if h : c1 = c2 then isTrue (congrArg Except.ok h)
    else isFalse (fun heq => h (Except.ok.inj heq))
  | .error _, .ok _ => isFalse (fun h => nomatch h)
  | .ok _, .error _ => isFalse (fun h => nomatch h)

def isISetEvidence (env : IrEnv) (v : TypedVReg) : Bool :=
  match v.ty with
  | .tISet => true
  | _ => vregIsISetOrigin env v.reg

def isSetEvidence (env : IrEnv) (v : TypedVReg) : Bool :=
  match v.ty with
  | .tSet _ => true
  | .tISet => false
  | _ => vregIsSetOrigin env v.reg

/--
Mirrors `lower_set_alg_checked` in `zed/selfhost/stage1_driver/lower_builtins_ext.zed`:
  * Detects `#iset` vs `#set` from both static `S1Type` and SSA origin hints.
  * Rejects any mixed combination `(r_is && a_set) || (r_set && a_is)` with
    `CheckErr.invalidMixedSetAlg op`.
  * Accepts homogeneous `#iset` (`retTy = .tISet`) or `#set(ety)` (`retTy = .tSet ety`).
-/
def lowerSetAlgChecked (env : IrEnv) (op : SetAlgOp) (recv arg : TypedVReg) :
    Except CheckErr LoweredCall :=
  let rIs := isISetEvidence env recv
  let aIs := isISetEvidence env arg
  let rSet := isSetEvidence env recv
  let aSet := isSetEvidence env arg
  if (rIs && aSet) || (rSet && aIs) then
    .error (.invalidMixedSetAlg op)
  else if rIs && aIs then
    .ok { callee := .isetOp op, retTy := .tISet, recv := recv.reg, arg := arg.reg }
  else
    match recv.ty, arg.ty with
    | .tSet e1, .tSet e2 =>
      if S1Type.beq e1 e2 then
        .ok { callee := .setOp op, retTy := .tSet e1, recv := recv.reg, arg := arg.reg }
      else
        .error (.invalidNonSetOperand op)
    | _, _ =>
      .error (.invalidNonSetOperand op)

theorem lowerSetAlgChecked_total (env : IrEnv) (op : SetAlgOp) (recv arg : TypedVReg) :
    (∃ call, lowerSetAlgChecked env op recv arg = .ok call) ∨
    (∃ err, lowerSetAlgChecked env op recv arg = .error err) := by
  cases h : lowerSetAlgChecked env op recv arg with
  | ok call => exact Or.inl ⟨call, rfl⟩
  | error err => exact Or.inr ⟨err, rfl⟩

theorem lowerSetAlgChecked_rejects_iset_set (env : IrEnv) (op : SetAlgOp)
    (r1 r2 : VReg) (e : S1Type) :
    lowerSetAlgChecked env op ⟨r1, .tISet⟩ ⟨r2, .tSet e⟩ =
      .error (.invalidMixedSetAlg op) := by
  simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence]

theorem lowerSetAlgChecked_rejects_set_iset (env : IrEnv) (op : SetAlgOp)
    (r1 r2 : VReg) (e : S1Type) :
    lowerSetAlgChecked env op ⟨r1, .tSet e⟩ ⟨r2, .tISet⟩ =
      .error (.invalidMixedSetAlg op) := by
  simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence]

theorem lowerSetAlgChecked_rejects_any_iset_origin_vs_set (env : IrEnv) (op : SetAlgOp)
    (r1 r2 : VReg) (e : S1Type)
    (hOrig : vregIsISetOrigin env r1 = true) :
    lowerSetAlgChecked env op ⟨r1, .tAny⟩ ⟨r2, .tSet e⟩ =
      .error (.invalidMixedSetAlg op) := by
  simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hOrig]

theorem lowerSetAlgChecked_preserves_iset (env : IrEnv) (op : SetAlgOp)
    (r1 r2 : VReg) :
    lowerSetAlgChecked env op ⟨r1, .tISet⟩ ⟨r2, .tISet⟩ =
      .ok { callee := .isetOp op, retTy := .tISet, recv := r1, arg := r2 } := by
  simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence]

theorem lowerSetAlgChecked_preserves_set (env : IrEnv) (op : SetAlgOp)
    (r1 r2 : VReg) (e : S1Type)
    (hNot1 : vregIsISetOrigin env r1 = false)
    (hNot2 : vregIsISetOrigin env r2 = false) :
    lowerSetAlgChecked env op ⟨r1, .tSet e⟩ ⟨r2, .tSet e⟩ =
      .ok { callee := .setOp op, retTy := .tSet e, recv := r1, arg := r2 } := by
  simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hNot1, hNot2, S1Type.beq_refl]

/-! ## Section 3: Canonical `IntervalSet` Value Representation & Value Equality (C47) -/

structure Interval where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

def Interval.wf (iv : Interval) : Prop := iv.lo ≤ iv.hi

def Interval.beq (a b : Interval) : Bool :=
  intEq a.lo b.lo && intEq a.hi b.hi

theorem Interval.beq_refl (iv : Interval) : Interval.beq iv iv = true := by
  simp [Interval.beq, intEq_refl]

theorem Interval.beq_eq {a b : Interval} (h : Interval.beq a b = true) : a = b := by
  cases a; cases b
  simp only [Interval.beq, Bool.and_eq_true] at h
  have hlo := intEq_eq h.1
  have hhi := intEq_eq h.2
  rw [hlo, hhi]

theorem Interval.beq_iff_eq (a b : Interval) : Interval.beq a b = true <-> a = b :=
  ⟨Interval.beq_eq, fun h => h ▸ Interval.beq_refl a⟩

abbrev ISetRep := List Interval

/-- Canonical sorted, disjoint, non-adjacent interval representation. -/
def isetNormalized : ISetRep -> Prop
  | [] => True
  | [iv] => iv.wf
  | iv1 :: iv2 :: rest =>
    iv1.wf ∧ iv1.hi + 1 < iv2.lo ∧ isetNormalized (iv2 :: rest)

/-- Semantic integer membership in an `IntervalSet`. -/
def isetMem (x : Int) : ISetRep -> Prop
  | [] => False
  | iv :: rest => (iv.lo ≤ x ∧ x ≤ iv.hi) ∨ isetMem x rest

/-- Mirrors `S1_AUX_ISET` pair-by-pair comparison in `rt_shim.c:s1_val_eq`. -/
def isetValEq : ISetRep -> ISetRep -> Bool
  | [], [] => true
  | a :: as, b :: bs => Interval.beq a b && isetValEq as bs
  | _, _ => false

theorem isetValEq_refl (s : ISetRep) : isetValEq s s = true := by
  induction s with
  | nil => rfl
  | cons iv rest ih =>
    simp [isetValEq, Interval.beq_refl, ih]

theorem isetValEq_eq : ∀ {s1 s2 : ISetRep}, isetValEq s1 s2 = true -> s1 = s2
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [isetValEq, Bool.and_eq_true] at h
    have ha := Interval.beq_eq h.1
    have has := isetValEq_eq h.2
    rw [ha, has]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

theorem isetValEq_iff_eq (s1 s2 : ISetRep) : isetValEq s1 s2 = true <-> s1 = s2 :=
  ⟨isetValEq_eq, fun h => h ▸ isetValEq_refl s1⟩

theorem isetValEq_symm {s1 s2 : ISetRep} (h : isetValEq s1 s2 = true) :
    isetValEq s2 s1 = true := by
  have heq := isetValEq_eq h
  rw [heq]
  exact isetValEq_refl s2

theorem isetValEq_trans {s1 s2 s3 : ISetRep}
    (h12 : isetValEq s1 s2 = true) (h23 : isetValEq s2 s3 = true) :
    isetValEq s1 s3 = true := by
  have h1 := isetValEq_eq h12
  have h2 := isetValEq_eq h23
  rw [h1, h2]
  exact isetValEq_refl s3

theorem isetValEq_preserves_mem {s1 s2 : ISetRep} (h : isetValEq s1 s2 = true) (x : Int) :
    isetMem x s1 <-> isetMem x s2 := by
  rw [isetValEq_eq h]

/-! ## Section 4: Runtime Heap, Tagged Values & Operational Soundness -/

abbrev Ptr := Nat

/-- Mirrors `S1_KIND_*` + `S1_AUX_ISET` runtime discrimination in `rt_shim.c`. -/
inductive RtKind where
  | kInt
  | kISetAux    -- S1_KIND_STR header with aux = S1_AUX_ISET (2)
  | kHashSet    -- S1_KIND_MAP backing Set(T)
  deriving Repr, DecidableEq

inductive HeapPayload where
  | isetObj (rep : ISetRep)
  | setObj (elems : List Int)
  deriving Repr

structure HeapCell where
  rc : Nat
  payload : HeapPayload
  deriving Repr

abbrev Heap := List (Ptr × HeapCell)

def heapGet : Heap -> Ptr -> Option HeapCell
  | [], _ => none
  | (p, c) :: rest, target =>
    if natEq p target then some c else heapGet rest target

def heapRcOf (h : Heap) (p : Ptr) : Nat :=
  match heapGet h p with
  | some c => c.rc
  | none => 0

def heapModRc (h : Heap) (p : Ptr) (f : Nat -> Nat) : Heap :=
  match h with
  | [] => []
  | (q, c) :: rest =>
    if natEq q p then (q, { c with rc := f c.rc }) :: rest
    else (q, c) :: heapModRc rest p f

def heapRcInc (h : Heap) (p : Ptr) : Heap := heapModRc h p (· + 1)
def heapRcDec (h : Heap) (p : Ptr) : Heap := heapModRc h p (· - 1)

theorem heapGet_modRc_same (h : Heap) (p : Ptr) (f : Nat -> Nat) :
    ∀ c, heapGet h p = some c ->
      heapGet (heapModRc h p f) p = some { c with rc := f c.rc } := by
  induction h with
  | nil => intro c hc; nomatch hc
  | cons hd rest ih =>
    rcases hd with ⟨q, cell⟩
    intro c hc
    cases hEq : natEq q p with
    | true =>
      simp only [heapGet, hEq] at hc
      injection hc with hcell
      subst hcell
      simp [heapModRc, heapGet, hEq]
    | false =>
      simp only [heapGet, hEq, Bool.false_eq_true, ↓reduceIte] at hc
      simp [heapModRc, heapGet, hEq, ih c hc]

theorem heapGet_modRc_other (h : Heap) (p q : Ptr) (f : Nat -> Nat) (hne : q ≠ p) :
    heapGet (heapModRc h p f) q = heapGet h q := by
  induction h with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨r, cell⟩
    cases hEqP : natEq r p with
    | true =>
      have hrp : r = p := natEq_eq hEqP
      have hneRQ : r ≠ q := fun h => hne (h.symm.trans hrp)
      have hEqQ : natEq r q = false := natEq_false_of_ne hneRQ
      simp [heapModRc, heapGet, hEqP, hEqQ]
    | false =>
      cases hEqQ : natEq r q with
      | true => simp [heapModRc, heapGet, hEqP, hEqQ]
      | false => simp [heapModRc, heapGet, hEqP, hEqQ, ih]

inductive RtVal where
  | vInt (n : Int)
  | vPtr (p : Ptr)
  deriving Repr

/-- Typing relation tying static `S1Type` to live heap cell payloads. -/
def HeapValTyped (h : Heap) : RtVal -> S1Type -> Prop
  | .vInt _, .tInt => True
  | .vPtr p, .tISet =>
    ∃ c rep, heapGet h p = some c ∧ c.rc > 0 ∧ c.payload = .isetObj rep
  | .vPtr p, .tSet _ =>
    ∃ c elems, heapGet h p = some c ∧ c.rc > 0 ∧ c.payload = .setObj elems
  | _, _ => False

theorem heap_tag_disjoint_iset_set (h : Heap) (v : RtVal) (e : S1Type) :
    HeapValTyped h v .tISet -> ¬ HeapValTyped h v (.tSet e) := by
  intro hI hS
  cases v with
  | vInt _ => exact hI
  | vPtr p =>
    rcases hI with ⟨c1, rep, hg1, _, hp1⟩
    rcases hS with ⟨c2, elems, hg2, _, hp2⟩
    rw [hg1] at hg2
    injection hg2 with hc
    subst hc
    rw [hp1] at hp2
    cases hp2

/-- Mirrors `rt_shim.c:s1_val_eq` for `S1_AUX_ISET` vs `Set` vs scalars. -/
def evalValEq (h : Heap) (a b : RtVal) : Bool :=
  match a, b with
  | .vInt x, .vInt y => intEq x y
  | .vPtr p1, .vPtr p2 =>
    match heapGet h p1, heapGet h p2 with
    | some c1, some c2 =>
      match c1.payload, c2.payload with
      | .isetObj r1, .isetObj r2 => isetValEq r1 r2
      | .setObj e1, .setObj e2 => intListEq e1 e2
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- Two distinct heap pointers holding identical `IntervalSet` payloads are value-equal. -/
theorem evalValEq_distinct_ptrs_same_iset (h : Heap) (p1 p2 : Ptr)
    (c1 c2 : HeapCell) (rep : ISetRep)
    (hg1 : heapGet h p1 = some c1) (hg2 : heapGet h p2 = some c2)
    (hp1 : c1.payload = .isetObj rep) (hp2 : c2.payload = .isetObj rep) :
    evalValEq h (.vPtr p1) (.vPtr p2) = true := by
  simp [evalValEq, hg1, hg2, hp1, hp2, isetValEq_refl]

/-- An `IntervalSet` value is NEVER value-equal to a `Set` value at runtime. -/
theorem evalValEq_iset_ne_set (h : Heap) (v1 v2 : RtVal) (e : S1Type)
    (h1 : HeapValTyped h v1 .tISet) (h2 : HeapValTyped h v2 (.tSet e)) :
    evalValEq h v1 v2 = false := by
  cases v1 with
  | vInt _ => exact False.elim h1
  | vPtr p1 =>
    cases v2 with
    | vInt _ => exact False.elim h2
    | vPtr p2 =>
      rcases h1 with ⟨c1, rep, hg1, _, hp1⟩
      rcases h2 with ⟨c2, elems, hg2, _, hp2⟩
      simp [evalValEq, hg1, hg2, hp1, hp2]

/-- Runtime set-algebra execution outcome (`mixedTypeTrap` models runtime tag fault). -/
inductive SetAlgOutcome where
  | okISet (rep : ISetRep)
  | okSet (elems : List Int)
  | mixedTypeTrap
  deriving Repr, DecidableEq

def evalSetAlg (h : Heap) (callee : RuntimeCallee) (v1 v2 : RtVal) : SetAlgOutcome :=
  match callee, v1, v2 with
  | .isetOp _, .vPtr p1, .vPtr p2 =>
    match heapGet h p1, heapGet h p2 with
    | some c1, some c2 =>
      match c1.payload, c2.payload with
      | .isetObj r1, .isetObj _ => .okISet r1
      | _, _ => .mixedTypeTrap
    | _, _ => .mixedTypeTrap
  | .setOp _, .vPtr p1, .vPtr p2 =>
    match heapGet h p1, heapGet h p2 with
    | some c1, some c2 =>
      match c1.payload, c2.payload with
      | .setObj e1, .setObj _ => .okSet e1
      | _, _ => .mixedTypeTrap
    | _, _ => .mixedTypeTrap
  | _, _, _ => .mixedTypeTrap

def outcomeMatchesType : SetAlgOutcome -> S1Type -> Prop
  | .okISet _, .tISet => True
  | .okSet _, .tSet _ => True
  | _, _ => False

/--
End-to-end Soundness Theorem (C32 + C47):
Whenever `lowerSetAlgChecked` accepts a call on statically typed values
`v1 : recv.ty`, `v2 : arg.ty` whose SSA origin tags agree with their runtime
types, evaluating the lowered runtime call never traps with `mixedTypeTrap`
and yields a result matching `call.retTy`.
-/
theorem checked_set_alg_no_mixed_trap
    (env : IrEnv) (h : Heap) (op : SetAlgOp)
    (recv arg : TypedVReg) (v1 v2 : RtVal) (call : LoweredCall)
    (hLower : lowerSetAlgChecked env op recv arg = .ok call)
    (hT1 : HeapValTyped h v1 recv.ty)
    (hT2 : HeapValTyped h v2 arg.ty)
    (hOrig1 : recv.ty ≠ .tISet -> vregIsISetOrigin env recv.reg = false)
    (hOrig2 : arg.ty ≠ .tISet -> vregIsISetOrigin env arg.reg = false) :
    evalSetAlg h call.callee v1 v2 ≠ .mixedTypeTrap ∧
    outcomeMatchesType (evalSetAlg h call.callee v1 v2) call.retTy := by
  cases hTy1 : recv.ty <;> cases hTy2 : arg.ty
  all_goals
    try (rw [hTy1] at hT1; cases v1 <;> exact False.elim hT1)
    try (rw [hTy2] at hT2; cases v2 <;> exact False.elim hT2)
  case tInt.tInt =>
    have hn1 : vregIsISetOrigin env recv.reg = false := hOrig1 (by rw [hTy1]; intro hc; cases hc)
    have hn2 : vregIsISetOrigin env arg.reg = false := hOrig2 (by rw [hTy2]; intro hc; cases hc)
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2, hn1, hn2] at hLower
  case tInt.tISet =>
    have hn1 : vregIsISetOrigin env recv.reg = false := hOrig1 (by rw [hTy1]; intro hc; cases hc)
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2, hn1] at hLower
    cases hS : vregIsSetOrigin env recv.reg <;> simp [hS] at hLower
  case tInt.tSet =>
    have hn1 : vregIsISetOrigin env recv.reg = false := hOrig1 (by rw [hTy1]; intro hc; cases hc)
    have hn2 : vregIsISetOrigin env arg.reg = false := hOrig2 (by rw [hTy2]; intro hc; cases hc)
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2, hn1, hn2] at hLower
  case tISet.tInt =>
    have hn2 : vregIsISetOrigin env arg.reg = false := hOrig2 (by rw [hTy2]; intro hc; cases hc)
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2, hn2] at hLower
    cases hS : vregIsSetOrigin env arg.reg <;> simp [hS] at hLower
  case tISet.tISet =>
    rw [hTy1] at hT1; rw [hTy2] at hT2
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2] at hLower
    subst hLower
    cases v1 with
    | vInt _ => exact False.elim hT1
    | vPtr p1 =>
      cases v2 with
      | vInt _ => exact False.elim hT2
      | vPtr p2 =>
        rcases hT1 with ⟨c1, rep1, hg1, _, hp1⟩
        rcases hT2 with ⟨c2, rep2, hg2, _, hp2⟩
        simp [evalSetAlg, hg1, hg2, hp1, hp2, outcomeMatchesType]
  case tISet.tSet =>
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2] at hLower
  case tSet.tInt =>
    have hn1 : vregIsISetOrigin env recv.reg = false := hOrig1 (by rw [hTy1]; intro hc; cases hc)
    have hn2 : vregIsISetOrigin env arg.reg = false := hOrig2 (by rw [hTy2]; intro hc; cases hc)
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2, hn1, hn2] at hLower
  case tSet.tISet =>
    simp [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2] at hLower
  case tSet.tSet e1 e2 =>
    have hn1 : vregIsISetOrigin env recv.reg = false := hOrig1 (by rw [hTy1]; intro hc; cases hc)
    have hn2 : vregIsISetOrigin env arg.reg = false := hOrig2 (by rw [hTy2]; intro hc; cases hc)
    simp only [lowerSetAlgChecked, isISetEvidence, isSetEvidence, hTy1, hTy2, hn1, hn2,
      Bool.and_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hLower
    cases hEq : S1Type.beq e1 e2 with
    | false => simp [hEq] at hLower
    | true =>
      simp only [hEq, ↓reduceIte, Except.ok.injEq] at hLower
      subst hLower
      rw [hTy1] at hT1; rw [hTy2] at hT2
      cases v1 with
      | vInt _ => exact False.elim hT1
      | vPtr p1 =>
        cases v2 with
        | vInt _ => exact False.elim hT2
        | vPtr p2 =>
          rcases hT1 with ⟨c1, el1, hg1, _, hp1⟩
          rcases hT2 with ⟨c2, el2, hg2, _, hp2⟩
          simp [evalSetAlg, hg1, hg2, hp1, hp2, outcomeMatchesType]

/-! ## Section 5: RC-Preserving `s1_map_set_rc` & Teardown (C47) -/

/--
A map entry stores a key pointer and a value pointer, together with the
per-container RC flags (`keyRc`, `valRc`) derived from `kvRcMask`.
-/
structure MapEntry where
  keyPtr : Ptr
  valPtr : Ptr
  deriving Repr

/--
Abstract RC store for a map/set keyed by heap pointers (e.g., `Set(IntervalSet)`
or `Map(IntervalSet, V)`). `rcTable p` tracks the exact reference count of heap
pointer `p`, and `keyEq` models structural key equality (`s1_val_eq` via `kkind = -1`).
-/
abbrev RcTable := Ptr -> Nat

def rcInc (tbl : RcTable) (p : Ptr) : RcTable :=
  fun q => if natEq q p then tbl q + 1 else tbl q

def rcDec (tbl : RcTable) (p : Ptr) : RcTable :=
  fun q => if natEq q p then tbl q - 1 else tbl q

def maybeRcInc (flag : Bool) (tbl : RcTable) (p : Ptr) : RcTable :=
  if flag then rcInc tbl p else tbl

def maybeRcDec (flag : Bool) (tbl : RcTable) (p : Ptr) : RcTable :=
  if flag then rcDec tbl p else tbl

/-- Number of live references held by a map's entries to pointer `p`. -/
def entryRefCount (keyRc valRc : Bool) (p : Ptr) : List MapEntry -> Nat
  | [] => 0
  | e :: rest =>
    (if keyRc && natEq p e.keyPtr then 1 else 0) +
    (if valRc && natEq p e.valPtr then 1 else 0) +
    entryRefCount keyRc valRc p rest

/--
Global RC Balance Invariant:
Every pointer `p`'s live reference count equals its external/stack base count
`base p` plus the exact number of references held inside the map `entries`.
-/
def RcBalanced (keyRc valRc : Bool) (base tbl : RcTable) (entries : List MapEntry) : Prop :=
  ∀ p, tbl p = base p + entryRefCount keyRc valRc p entries

/--
Mirrors `s1_map_set_rc` in `rt_shim.c`:
  * If an existing entry matches `kPtr` under structural key equality `keyEq`,
    retain the new value (if `valRc`) and release the old value (if `valRc`),
    keeping the existing key slot (no duplicate key entry, no extra key RC).
  * Otherwise, retain both `kPtr` (if `keyRc`) and `vPtr` (if `valRc`) and
    insert `{ keyPtr := kPtr, valPtr := vPtr }`.
-/
def mapSetRcGo (keyEq : Ptr -> Ptr -> Bool) (keyRc valRc : Bool)
    (kPtr vPtr : Ptr) (tbl : RcTable) : List MapEntry -> Option (List MapEntry × RcTable)
  | [] => none
  | e :: rest =>
    if keyEq e.keyPtr kPtr then
      let tbl1 := maybeRcInc valRc tbl vPtr
      let tbl2 := maybeRcDec valRc tbl1 e.valPtr
      some ({ keyPtr := e.keyPtr, valPtr := vPtr } :: rest, tbl2)
    else
      match mapSetRcGo keyEq keyRc valRc kPtr vPtr tbl rest with
      | some (rest', tbl') => some (e :: rest', tbl')
      | none => none

def mapSetRcStep (keyEq : Ptr -> Ptr -> Bool) (keyRc valRc : Bool)
    (kPtr vPtr : Ptr) (entries : List MapEntry) (tbl : RcTable) :
    List MapEntry × RcTable :=
  match mapSetRcGo keyEq keyRc valRc kPtr vPtr tbl entries with
  | some res => res
  | none =>
    let tbl1 := maybeRcInc keyRc tbl kPtr
    let tbl2 := maybeRcInc valRc tbl1 vPtr
    ({ keyPtr := kPtr, valPtr := vPtr } :: entries, tbl2)

/-- Helper: `maybeRcInc` + `maybeRcDec` updates `tbl p` by the exact delta when `e.valPtr` is replaced. -/
theorem maybeRcInc_apply (flag : Bool) (tbl : RcTable) (x p : Ptr) :
    maybeRcInc flag tbl x p = tbl p + (if flag && natEq p x then 1 else 0) := by
  cases flag <;> cases h : natEq p x <;> simp [maybeRcInc, rcInc, h]

theorem maybeRcDec_apply (flag : Bool) (tbl : RcTable) (x p : Ptr) :
    maybeRcDec flag tbl x p = tbl p - (if flag && natEq p x then 1 else 0) := by
  cases flag <;> cases h : natEq p x <;> simp [maybeRcDec, rcDec, h]

theorem mapSetRcGo_preserves_rc
    (keyEq : Ptr -> Ptr -> Bool) (keyRc valRc : Bool)
    (kPtr vPtr : Ptr) (base tbl : RcTable)
    (entries entries' : List MapEntry) (tbl' : RcTable)
    (hBal : RcBalanced keyRc valRc base tbl entries)
    (hGo : mapSetRcGo keyEq keyRc valRc kPtr vPtr tbl entries = some (entries', tbl')) :
    RcBalanced keyRc valRc base tbl' entries' := by
  induction entries generalizing entries' tbl' base with
  | nil => nomatch hGo
  | cons e rest ih =>
    simp only [mapSetRcGo] at hGo
    cases hMatch : keyEq e.keyPtr kPtr with
    | true =>
      simp only [hMatch, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hGo
      rcases hGo with ⟨rfl, rfl⟩
      intro p
      have hp := hBal p
      rw [maybeRcDec_apply, maybeRcInc_apply, hp]
      simp only [entryRefCount]
      omega
    | false =>
      simp only [hMatch, Bool.false_eq_true, ↓reduceIte] at hGo
      cases hRec : mapSetRcGo keyEq keyRc valRc kPtr vPtr tbl rest with
      | none => rw [hRec] at hGo; nomatch hGo
      | some res =>
        rcases res with ⟨rest', tbl1⟩
        rw [hRec] at hGo
        simp only [Option.some.injEq, Prod.mk.injEq] at hGo
        rcases hGo with ⟨rfl, rfl⟩
        let base' : RcTable := fun p =>
          base p +
          (if keyRc && natEq p e.keyPtr then 1 else 0) +
          (if valRc && natEq p e.valPtr then 1 else 0)
        have hBalRest : RcBalanced keyRc valRc base' tbl rest := by
          intro p
          have hp := hBal p
          simp only [entryRefCount] at hp
          simp only [base']
          omega
        have hRes := ih base' rest' tbl1 hBalRest hRec
        intro p
        have hp := hRes p
        simp only [base', entryRefCount] at hp ⊢
        omega

/--
Single-step RC Preservation Theorem (C47):
Every call to `mapSetRcStep` (whether inserting a fresh key or overwriting an
existing structurally-equal key) preserves `RcBalanced` exactly.
-/
theorem mapSetRcStep_preserves_rc
    (keyEq : Ptr -> Ptr -> Bool) (keyRc valRc : Bool)
    (kPtr vPtr : Ptr) (base tbl : RcTable)
    (entries : List MapEntry)
    (hBal : RcBalanced keyRc valRc base tbl entries) :
    let res := mapSetRcStep keyEq keyRc valRc kPtr vPtr entries tbl
    RcBalanced keyRc valRc base res.2 res.1 := by
  simp only [mapSetRcStep]
  cases hGo : mapSetRcGo keyEq keyRc valRc kPtr vPtr tbl entries with
  | some res =>
    rcases res with ⟨entries', tbl'⟩
    exact mapSetRcGo_preserves_rc keyEq keyRc valRc kPtr vPtr base tbl entries entries' tbl' hBal hGo
  | none =>
    intro p
    dsimp only
    have hp := hBal p
    rw [maybeRcInc_apply, maybeRcInc_apply, hp]
    simp only [entryRefCount]
    omega

/-- Multi-step sequence of `s1_map_set_rc` operations. -/
def mapSetRcIter (keyEq : Ptr -> Ptr -> Bool) (keyRc valRc : Bool)
    (ops : List (Ptr × Ptr)) (entries : List MapEntry) (tbl : RcTable) :
    List MapEntry × RcTable :=
  match ops with
  | [] => (entries, tbl)
  | (k, v) :: rest =>
    let next := mapSetRcStep keyEq keyRc valRc k v entries tbl
    mapSetRcIter keyEq keyRc valRc rest next.1 next.2

/-- Multi-step RC Preservation Theorem (C47). -/
theorem mapSetRcIter_preserves_rc
    (keyEq : Ptr -> Ptr -> Bool) (keyRc valRc : Bool)
    (ops : List (Ptr × Ptr)) (base tbl : RcTable) (entries : List MapEntry)
    (hBal : RcBalanced keyRc valRc base tbl entries) :
    let res := mapSetRcIter keyEq keyRc valRc ops entries tbl
    RcBalanced keyRc valRc base res.2 res.1 := by
  induction ops generalizing entries tbl with
  | nil => exact hBal
  | cons op rest ih =>
    rcases op with ⟨k, v⟩
    simp only [mapSetRcIter]
    exact ih _ _ (mapSetRcStep_preserves_rc keyEq keyRc valRc k v base tbl entries hBal)

/-- Container teardown: releases every retained key and value slot. -/
def mapDropRc (keyRc valRc : Bool) : List MapEntry -> RcTable -> RcTable
  | [], tbl => tbl
  | e :: rest, tbl =>
    let tbl1 := maybeRcDec keyRc tbl e.keyPtr
    let tbl2 := maybeRcDec valRc tbl1 e.valPtr
    mapDropRc keyRc valRc rest tbl2

/-- Exact Teardown Theorem (C47): dropping a balanced map restores `base` exactly. -/
theorem mapDropRc_exact
    (keyRc valRc : Bool) (base tbl : RcTable) (entries : List MapEntry)
    (hBal : RcBalanced keyRc valRc base tbl entries) :
    ∀ p, mapDropRc keyRc valRc entries tbl p = base p := by
  induction entries generalizing tbl with
  | nil =>
    intro p
    have hp := hBal p
    simp only [entryRefCount, Nat.add_zero] at hp
    exact hp
  | cons e rest ih =>
    have hBalNext : RcBalanced keyRc valRc base
        (maybeRcDec valRc (maybeRcDec keyRc tbl e.keyPtr) e.valPtr) rest := by
      intro p
      have hp := hBal p
      rw [maybeRcDec_apply, maybeRcDec_apply, hp]
      simp only [entryRefCount]
      omega
    exact ih _ hBalNext

/-- Zero-Leak Corollary (C47): starting from empty map + base counts, any sequence
    of `s1_map_set_rc` operations followed by teardown leaves zero leaked references. -/
theorem mapDropRc_zero_leak
    (keyEq : Ptr -> Ptr -> Bool) (kty vty : S1Type)
    (ops : List (Ptr × Ptr)) (base : RcTable) :
    let mask := kvRcMask kty vty
    let keyRc := kvRcHasKey mask
    let valRc := kvRcHasVal mask
    let res := mapSetRcIter keyEq keyRc valRc ops [] base
    ∀ p, mapDropRc keyRc valRc res.1 res.2 p = base p := by
  intro mask keyRc valRc res p
  have hInit : RcBalanced keyRc valRc base base [] := by
    intro q; simp [entryRefCount]
  have hAfter := mapSetRcIter_preserves_rc keyEq keyRc valRc ops base base [] hInit
  exact mapDropRc_exact keyRc valRc base res.2 res.1 hAfter p

/-! ## Section 6: Executable Counterexample, Refutation & Regression Theorems (`decide`) -/

/-- C32 Refutation 1: `IntervalSet.union(Set(int))` is statically rejected. -/
theorem c32_refute_iset_union_set :
    lowerSetAlgChecked [] .union ⟨0, .tISet⟩ ⟨1, .tSet .tInt⟩ =
      .error (.invalidMixedSetAlg .union) := by
  decide

/-- C32 Refutation 2: `Set(int).union(IntervalSet)` is statically rejected. -/
theorem c32_refute_set_union_iset :
    lowerSetAlgChecked [] .union ⟨0, .tSet .tInt⟩ ⟨1, .tISet⟩ =
      .error (.invalidMixedSetAlg .union) := by
  decide

/-- C32 Refutation 3: All three algebraic ops reject mixed `IntervalSet`/`Set` in both directions. -/
theorem c32_refute_all_mixed_ops :
    lowerSetAlgChecked [] .union ⟨0, .tISet⟩ ⟨1, .tSet .tInt⟩ = .error (.invalidMixedSetAlg .union) ∧
    lowerSetAlgChecked [] .intersect ⟨0, .tISet⟩ ⟨1, .tSet .tInt⟩ = .error (.invalidMixedSetAlg .intersect) ∧
    lowerSetAlgChecked [] .diff ⟨0, .tISet⟩ ⟨1, .tSet .tInt⟩ = .error (.invalidMixedSetAlg .diff) ∧
    lowerSetAlgChecked [] .union ⟨0, .tSet .tInt⟩ ⟨1, .tISet⟩ = .error (.invalidMixedSetAlg .union) ∧
    lowerSetAlgChecked [] .intersect ⟨0, .tSet .tInt⟩ ⟨1, .tISet⟩ = .error (.invalidMixedSetAlg .intersect) ∧
    lowerSetAlgChecked [] .diff ⟨0, .tSet .tInt⟩ ⟨1, .tISet⟩ = .error (.invalidMixedSetAlg .diff) := by
  decide

/-- C32 Refutation 4: Even when typed `#any`, an SSA `s1_iset_from_arr` chain vs `#set` is rejected. -/
theorem c32_refute_ssa_origin_mixed :
    let env : IrEnv := [(10, .isetFromArr), (11, .copy 10), (12, .setAlgCall .union 11 99)]
    lowerSetAlgChecked env .union ⟨12, .tAny⟩ ⟨20, .tSet .tInt⟩ =
      .error (.invalidMixedSetAlg .union) := by
  decide

/-- C47 Acceptance: Homogeneous `IntervalSet` and `Set(int)` calls lower cleanly with exact return types. -/
theorem c47_accept_homogeneous_ops :
    lowerSetAlgChecked [] .union ⟨1, .tISet⟩ ⟨2, .tISet⟩ =
      .ok { callee := .isetOp .union, retTy := .tISet, recv := 1, arg := 2 } ∧
    lowerSetAlgChecked [] .intersect ⟨3, .tSet .tInt⟩ ⟨4, .tSet .tInt⟩ =
      .ok { callee := .setOp .intersect, retTy := .tSet .tInt, recv := 3, arg := 4 } := by
  decide

/-- C47 Runtime Separation: Distinct heap pointers with equal intervals are value-equal,
    while an `IntervalSet` pointer and a `Set` pointer are never equal and trap if mixed. -/
theorem c47_runtime_value_eq_and_mixed_trap :
    let rep : ISetRep := [⟨1, 5⟩, ⟨10, 20⟩]
    let h : Heap := [
      (1, { rc := 1, payload := .isetObj rep }),
      (2, { rc := 1, payload := .isetObj rep }),
      (3, { rc := 1, payload := .setObj [1, 2, 3] })
    ]
    evalValEq h (.vPtr 1) (.vPtr 2) = true ∧
    evalValEq h (.vPtr 1) (.vPtr 3) = false ∧
    evalSetAlg h (.isetOp .union) (.vPtr 1) (.vPtr 3) = .mixedTypeTrap ∧
    evalSetAlg h (.isetOp .union) (.vPtr 1) (.vPtr 2) = .okISet rep := by
  decide

/--
C47 Counterexample: Pointer-identity equality (`natEq`) duplicates two distinct
heap pointers holding the same `IntervalSet`, whereas structural equality (`s1_val_eq`
via `s1MapKeyKind #iset = -1`) deduplicates them into a single entry!
-/
theorem c47_counterexample_ptr_id_duplicates_vs_structural_dedup :
    let rep : ISetRep := [⟨1, 5⟩]
    let h : Heap := [
      (10, { rc := 1, payload := .isetObj rep }),
      (20, { rc := 1, payload := .isetObj rep })
    ]
    let structEq : Ptr -> Ptr -> Bool := fun a b => evalValEq h (.vPtr a) (.vPtr b)
    let base : RcTable := fun p => if natEq p 10 || natEq p 20 then 1 else 0
    let ops : List (Ptr × Ptr) := [(10, 100), (20, 200)]
    let ptrIdRes := mapSetRcIter natEq true false ops [] base
    let structRes := mapSetRcIter structEq true false ops [] base
    ptrIdRes.1.length = 2 ∧ structRes.1.length = 1 := by
  decide

/--
C47 Counterexample / Concrete RC Audit: Overwriting a structurally-equal `IntervalSet`
key with a new `IntervalSet` value updates RCs cleanly (old val decremented, new val
incremented, no duplicate key retain), and teardown restores exact base RCs.
-/
theorem c47_counterexample_rc_overwrite_and_teardown :
    let repK : ISetRep := [⟨0, 10⟩]
    let repV1 : ISetRep := [⟨1, 2⟩]
    let repV2 : ISetRep := [⟨3, 4⟩]
    let h : Heap := [
      (1, { rc := 1, payload := .isetObj repK }),
      (2, { rc := 1, payload := .isetObj repK }),
      (3, { rc := 1, payload := .isetObj repV1 }),
      (4, { rc := 1, payload := .isetObj repV2 })
    ]
    let structEq : Ptr -> Ptr -> Bool := fun a b => evalValEq h (.vPtr a) (.vPtr b)
    let base : RcTable := fun p => if natEq p 1 || natEq p 2 || natEq p 3 || natEq p 4 then 1 else 0
    let mask := kvRcMask .tISet .tISet
    let kRc := kvRcHasKey mask
    let vRc := kvRcHasVal mask
    let res := mapSetRcIter structEq kRc vRc [(1, 3), (2, 4)] [] base
    let afterDrop := mapDropRc kRc vRc res.1 res.2
    -- After insert (1,3) then overwrite (2,4): ptr 1 held (rc=2), ptr 2 not retained (rc=1),
    -- ptr 3 released back to 1, ptr 4 retained (rc=2).
    res.2 1 = 2 ∧ res.2 2 = 1 ∧ res.2 3 = 1 ∧ res.2 4 = 2 ∧
    -- After teardown: all 4 pointers return to exact base rc = 1.
    afterDrop 1 = 1 ∧ afterDrop 2 = 1 ∧ afterDrop 3 = 1 ∧ afterDrop 4 = 1 := by
  decide

end Stage1C32C47IntervalSetTypeSepSound
