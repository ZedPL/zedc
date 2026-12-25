/-
  Wave 49 — Stage 1 C47 & C48 Typed `#iset` & `#zset` Static Dispatch Soundness Proofs
  (`w49_lean_stage1c47c48typedisetzsetsound`, Proof #437).

  Models and machine-checks:
  1. Stage 1 Type System (`S1Type`) with distinct `#iset`, `#set`, `#zset`, `#int`, `#any`,
     explicit structural equality (`S1Type.beq` / `S1Type.beq_iff_eq`), and `s1MapKeyKind` /
     `s1TyIsRc` metadata classification (zero derived recursive instances, zero opaque decls).
  2. Dedicated `#iset` Type Soundness (`C47`):
     - (a) Structural equality (`isetEq`) on `IntervalSet`, Perceus RC balance (`RcExact`),
       deduplication in `Set`/`Map` keys, structural lookup hits, zero leaks on teardown and
       after arbitrary `n` iterated overwrites, plus negative controls for untracked/ptr-id.
     - (b) Static rejection of `IntervalSet.union(Set(int))` and `Set(int).union(IntervalSet)`
       across direct calls, struct fields, and typed helper boundaries.
  3. Typed `ZSet` Static Dispatch Soundness (`C48`):
     - Static type-directed dispatch for binary operators (`+`, `-`, `*`, `<`, `==`) and ZSet
       methods (`zset_count`, `zset_negate`, `zset_add`, `zset_distinct`) on `#zset` vs `#int`.
     - Eliminates the legacy runtime ZSet address-sniffer table (zero false aliasing between
       integers and live ZSet heap addresses, O(1) fast-path integer arithmetic regardless of
       live ZSet count) and statically rejects `zset + 5`, `zset * 2`, `zset < zset`, and
       `arr.zset_count()`.

  Standalone zero-trust Lean 4.36 proof (zero external imports, core foundations only).
-/

namespace ZedVerify.Stage1C47C48TypedIsetZSetSound

/-! ============================================================================
    PART 1: STAGE 1 TYPE SYSTEM (`S1Type`) & METADATA CLASSIFICATION
    ============================================================================ -/

/-- Core Stage 1 types including dedicated `#iset`, `#set`, `#zset`, `#int`, `#any`. -/
inductive S1Type where
  | tInt | tBool | tIset | tZset | tAny
  | tSet (elem : S1Type)
  | tArr (elem : S1Type)
  | tMap (key val : S1Type)
  | tStruct (id : Nat)

/-- Explicit structural equality on `S1Type` (avoids opaque derived instances). -/
def S1Type.beq : S1Type → S1Type → Bool
  | .tInt, .tInt | .tBool, .tBool | .tIset, .tIset | .tZset, .tZset | .tAny, .tAny => true
  | .tSet e1, .tSet e2 | .tArr e1, .tArr e2 => e1.beq e2
  | .tMap k1 v1, .tMap k2 v2 => k1.beq k2 && v1.beq v2
  | .tStruct i1, .tStruct i2 => i1 == i2
  | _, _ => false

theorem S1Type.beq_refl (t : S1Type) : t.beq t = true := by
  induction t with
  | tInt | tBool | tIset | tZset | tAny => rfl
  | tSet _ ih | tArr _ ih => exact ih
  | tMap _ _ ihk ihv => simp [S1Type.beq, ihk, ihv]
  | tStruct _ => simp [S1Type.beq]

theorem S1Type.eq_of_beq : ∀ {a b : S1Type}, a.beq b = true → a = b
  | .tInt, .tInt, _ | .tBool, .tBool, _ | .tIset, .tIset, _
  | .tZset, .tZset, _ | .tAny, .tAny, _ => rfl
  | .tSet _, .tSet _, h => congrArg S1Type.tSet (S1Type.eq_of_beq h)
  | .tArr _, .tArr _, h => congrArg S1Type.tArr (S1Type.eq_of_beq h)
  | .tMap _ _, .tMap _ _, h => by
      simp [S1Type.beq, Bool.and_eq_true] at h
      rw [S1Type.eq_of_beq h.1, S1Type.eq_of_beq h.2]
  | .tStruct _, .tStruct _, h => by
      simp [S1Type.beq] at h
      exact congrArg S1Type.tStruct h

theorem S1Type.beq_iff_eq (a b : S1Type) : a.beq b = true ↔ a = b :=
  ⟨S1Type.eq_of_beq, fun h => h ▸ S1Type.beq_refl a⟩

theorem tIset_ne_tSet (e : S1Type) : S1Type.tIset ≠ S1Type.tSet e := by intro h; cases h
theorem tIset_ne_tZset : S1Type.tIset ≠ S1Type.tZset := by intro h; cases h
theorem tIset_ne_tInt : S1Type.tIset ≠ S1Type.tInt := by intro h; cases h
theorem tIset_ne_tAny : S1Type.tIset ≠ S1Type.tAny := by intro h; cases h
theorem tZset_ne_tInt : S1Type.tZset ≠ S1Type.tInt := by intro h; cases h
theorem tZset_ne_tAny : S1Type.tZset ≠ S1Type.tAny := by intro h; cases h
theorem tZset_ne_tArr (e : S1Type) : S1Type.tZset ≠ S1Type.tArr e := by intro h; cases h

/-- Map/Set key representation kind (`s1_map_key_kind` in `lower_box.zed`). -/
inductive MapKeyKind where | kScalar | kGenericRc

def s1MapKeyKind : S1Type → MapKeyKind
  | .tInt | .tBool => .kScalar
  | .tIset | .tZset | .tAny | .tSet _ | .tArr _ | .tMap _ _ | .tStruct _ => .kGenericRc

/-- Perceus RC tracking classification (`rc_meta.zed`). -/
def s1TyIsRc : S1Type → Bool
  | .tInt | .tBool => false
  | .tIset | .tZset | .tAny | .tSet _ | .tArr _ | .tMap _ _ | .tStruct _ => true

theorem iset_map_key_kind_generic : s1MapKeyKind .tIset = .kGenericRc := rfl
theorem iset_ty_is_rc : s1TyIsRc .tIset = true := rfl
theorem zset_map_key_kind_generic : s1MapKeyKind .tZset = .kGenericRc := rfl
theorem zset_ty_is_rc : s1TyIsRc .tZset = true := rfl
theorem int_map_key_kind_scalar : s1MapKeyKind .tInt = .kScalar := rfl
theorem int_ty_not_rc : s1TyIsRc .tInt = false := rfl

theorem rc_iff_generic_key (t : S1Type) : s1TyIsRc t = true ↔ s1MapKeyKind t = .kGenericRc := by
  cases t <;> simp [s1TyIsRc, s1MapKeyKind]

/-! ============================================================================
    PART 2: C47(a) — `#iset` STRUCTURAL EQUALITY, DEDUPLICATION, & RC SOUNDNESS
    ============================================================================ -/

/-- Closed integer interval `[lo..=hi]`. -/
structure Interval where
  lo : Int
  hi : Int

def Interval.beq (a b : Interval) : Bool := (a.lo == b.lo) && (a.hi == b.hi)

theorem Interval.beq_iff_eq (a b : Interval) : a.beq b = true ↔ a = b := by
  cases a; cases b; simp [Interval.beq, Bool.and_eq_true]

/-- Canonical `IntervalSet` payload (sorted disjoint list of closed intervals). -/
abbrev IntervalSetVal := List Interval

/-- Structural equality on `IntervalSetVal` (`s1_iset_eq` in `rt_shim.c`). -/
def isetEq : IntervalSetVal → IntervalSetVal → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beq b && isetEq as bs
  | _, _ => false

theorem isetEq_refl (xs : IntervalSetVal) : isetEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isetEq, (Interval.beq_iff_eq x x).mpr rfl, ih]

theorem isetEq_eq_of_true : ∀ {xs ys : IntervalSetVal}, isetEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp [isetEq, Bool.and_eq_true] at h
      rw [(Interval.beq_iff_eq a b).mp h.1, isetEq_eq_of_true h.2]

theorem isetEq_iff_eq (xs ys : IntervalSetVal) : isetEq xs ys = true ↔ xs = ys :=
  ⟨isetEq_eq_of_true, fun h => h ▸ isetEq_refl xs⟩

theorem isetEq_symm {xs ys : IntervalSetVal} (h : isetEq xs ys = true) : isetEq ys xs = true :=
  (isetEq_iff_eq ys xs).mpr ((isetEq_iff_eq xs ys).mp h).symm

theorem isetEq_trans {xs ys zs : IntervalSetVal}
    (h1 : isetEq xs ys = true) (h2 : isetEq ys zs = true) : isetEq xs zs = true :=
  (isetEq_iff_eq xs zs).mpr (((isetEq_iff_eq xs ys).mp h1).trans ((isetEq_iff_eq ys zs).mp h2))

/-- Reference-count map from heap allocation ID to live RC count. -/
abbrev RcMap := Nat → Nat

def incRc (rc : RcMap) (id : Nat) : RcMap := fun x => if x == id then rc x + 1 else rc x
def decRc (rc : RcMap) (id : Nat) : RcMap := fun x => if x == id then rc x - 1 else rc x
def incOptRc (rc : RcMap) : Option Nat → RcMap | none => rc | some id => incRc rc id
def decOptRc (rc : RcMap) : Option Nat → RcMap | none => rc | some id => decRc rc id

/-- Entry in an `#iset`-keyed `Set`/`Map` (`valId = none` for `Set`, `some v` for `Map`). -/
structure IsetMapEntry where
  keyId : Nat
  keyVal : IntervalSetVal
  valId : Option Nat

def entryOwned (e : IsetMapEntry) (id : Nat) : Nat :=
  (if id == e.keyId then 1 else 0) +
  (match e.valId with | some vid => if id == vid then 1 else 0 | none => 0)

def mapOwned : List IsetMapEntry → Nat → Nat
  | [], _ => 0
  | e :: rest, id => entryOwned e id + mapOwned rest id

/-- Exact Perceus RC balance: every allocation's RC equals its owned count (0 leaks, 0 UAF). -/
def RcExact (rc : RcMap) (entries : List IsetMapEntry) : Prop :=
  ∀ id, rc id = mapOwned entries id

def HasKey : List IsetMapEntry → IntervalSetVal → Bool
  | [], _ => false
  | e :: rest, k => isetEq e.keyVal k || HasKey rest k

def NoDupKeys : List IsetMapEntry → Prop
  | [] => True
  | e :: rest => HasKey rest e.keyVal = false ∧ NoDupKeys rest

def mapLookup : List IsetMapEntry → IntervalSetVal → Option (Option Nat)
  | [], _ => none
  | e :: rest, k => if isetEq e.keyVal k then some e.valId else mapLookup rest k

/-- Replaces a structurally equal key's value in place, updating old/new value RC. -/
def mapReplaceTyped (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat) : RcMap × List IsetMapEntry :=
  match entries with
  | [] => (rc, [])
  | e :: rest =>
      if isetEq e.keyVal kVal then
        (incOptRc (decOptRc rc e.valId) newVal,
         { keyId := e.keyId, keyVal := e.keyVal, valId := newVal } :: rest)
      else
        let (rc', rest') := mapReplaceTyped rc rest kVal newVal
        (rc', e :: rest')

/-- Typed `#iset` `Map.set` / `Set.insert`: structurally deduplicates keys and updates RC. -/
def mapSetTyped (rc : RcMap) (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) : RcMap × List IsetMapEntry :=
  if HasKey entries kVal then
    mapReplaceTyped rc entries kVal vId
  else
    (incOptRc (incRc rc kId) vId,
     { keyId := kId, keyVal := kVal, valId := vId } :: entries)

/-- Perceus teardown of an entire `#iset`-keyed `Set`/`Map`. -/
def mapDropAll (rc : RcMap) : List IsetMapEntry → RcMap
  | [] => rc
  | e :: rest => mapDropAll (decOptRc (decRc rc e.keyId) e.valId) rest

private theorem incOptRc_eval (rc : RcMap) (ov : Option Nat) (id : Nat) :
    incOptRc rc ov id = rc id + (match ov with | some vid => if id == vid then 1 else 0 | none => 0) := by
  cases ov with
  | none => simp [incOptRc]
  | some vid => simp only [incOptRc, incRc]; cases (id == vid) <;> simp

private theorem decOptRc_eval (rc : RcMap) (ov : Option Nat) (id : Nat) :
    decOptRc rc ov id = rc id - (match ov with | some vid => if id == vid then 1 else 0 | none => 0) := by
  cases ov with
  | none => simp [decOptRc]
  | some vid => simp only [decOptRc, decRc]; cases (id == vid) <;> simp

private theorem mapReplaceTyped_rc_delta (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat)
    (hge : ∀ id, mapOwned entries id ≤ rc id) :
    ∀ id, (mapReplaceTyped rc entries kVal newVal).1 id + mapOwned entries id =
          rc id + mapOwned (mapReplaceTyped rc entries kVal newVal).2 id := by
  induction entries with
  | nil => intro id; simp [mapReplaceTyped]
  | cons e rest ih =>
      intro id; simp only [mapReplaceTyped]
      by_cases hk : isetEq e.keyVal kVal = true
      · simp only [hk, ↓reduceIte, mapOwned, entryOwned]
        rw [incOptRc_eval, decOptRc_eval]
        have hle := hge id; simp only [mapOwned, entryOwned] at hle; omega
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hge_rest : ∀ x, mapOwned rest x ≤ rc x := fun x => by
          have hx := hge x; simp only [mapOwned] at hx; omega
        have hrec := ih hge_rest id; simp only [mapOwned]; omega

theorem mapReplaceTyped_preserves_rcExact (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat) (hex : RcExact rc entries) :
    RcExact (mapReplaceTyped rc entries kVal newVal).1 (mapReplaceTyped rc entries kVal newVal).2 := by
  intro id
  have hdelta := mapReplaceTyped_rc_delta rc entries kVal newVal (fun x => Nat.le_of_eq (hex x).symm) id
  have h0 := hex id; omega

/-- Core RC preservation for `mapSetTyped`: zero leaks and zero use-after-free on every insert/overwrite. -/
theorem mapSetTyped_preserves_rcExact (rc : RcMap) (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) (hex : RcExact rc entries) :
    RcExact (mapSetTyped rc entries kId kVal vId).1 (mapSetTyped rc entries kId kVal vId).2 := by
  simp only [mapSetTyped]
  by_cases hh : HasKey entries kVal = true
  · simp only [hh, ↓reduceIte]
    exact mapReplaceTyped_preserves_rcExact rc entries kVal vId hex
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    intro id; rw [incOptRc_eval]; simp only [incRc, mapOwned, entryOwned, hex id]
    cases (id == kId) <;> simp <;> omega

theorem mapReplaceTyped_len (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat) :
    (mapReplaceTyped rc entries kVal newVal).2.length = entries.length := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
      simp only [mapReplaceTyped]
      by_cases hk : isetEq e.keyVal kVal = true <;> simp [hk, ih]

/-- Structural deduplication: inserting a structurally equal `IntervalSet` does not grow the map. -/
theorem mapSetTyped_dedup_len (rc : RcMap) (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) (hh : HasKey entries kVal = true) :
    (mapSetTyped rc entries kId kVal vId).2.length = entries.length := by
  simp only [mapSetTyped, hh, ↓reduceIte]
  exact mapReplaceTyped_len rc entries kVal vId

theorem mapReplaceTyped_hasKey (rc : RcMap) (entries : List IsetMapEntry)
    (kVal q : IntervalSetVal) (newVal : Option Nat) :
    HasKey (mapReplaceTyped rc entries kVal newVal).2 q = HasKey entries q := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
      simp only [mapReplaceTyped]
      by_cases hk : isetEq e.keyVal kVal = true <;> simp [hk, HasKey, ih]

theorem mapSetTyped_hasKey_self (rc : RcMap) (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) :
    HasKey (mapSetTyped rc entries kId kVal vId).2 kVal = true := by
  simp only [mapSetTyped]
  by_cases hh : HasKey entries kVal = true
  · simp only [hh, ↓reduceIte, mapReplaceTyped_hasKey]
  · simp [hh, HasKey, isetEq_refl]

theorem mapReplaceTyped_noDupKeys (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat) (hnd : NoDupKeys entries) :
    NoDupKeys (mapReplaceTyped rc entries kVal newVal).2 := by
  induction entries with
  | nil => trivial
  | cons e rest ih =>
      simp only [mapReplaceTyped]
      by_cases hk : isetEq e.keyVal kVal = true
      · simp [hk, NoDupKeys, hnd.1, hnd.2]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [mapReplaceTyped_hasKey]; exact hnd.1, ih hnd.2⟩

theorem mapSetTyped_preserves_noDupKeys (rc : RcMap) (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) (hnd : NoDupKeys entries) :
    NoDupKeys (mapSetTyped rc entries kId kVal vId).2 := by
  simp only [mapSetTyped]
  by_cases hh : HasKey entries kVal = true
  · simp only [hh, ↓reduceIte]
    exact mapReplaceTyped_noDupKeys rc entries kVal vId hnd
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Bool.eq_false_iff.mpr hh, hnd⟩

private theorem mapReplaceTyped_lookup_hit (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat) (hh : HasKey entries kVal = true) :
    mapLookup (mapReplaceTyped rc entries kVal newVal).2 kVal = some newVal := by
  induction entries with
  | nil => simp [HasKey] at hh
  | cons e rest ih =>
      simp only [mapReplaceTyped]
      by_cases hk : isetEq e.keyVal kVal = true
      · simp [hk, mapLookup]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte, mapLookup]
        simp only [HasKey, hk, Bool.false_or] at hh
        exact ih hh

/-- Structural lookup succeeds for any equal `IntervalSetVal` regardless of allocation ID. -/
theorem mapSetTyped_lookup_hit (rc : RcMap) (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) :
    mapLookup (mapSetTyped rc entries kId kVal vId).2 kVal = some vId := by
  simp only [mapSetTyped]
  by_cases hh : HasKey entries kVal = true
  · simp only [hh, ↓reduceIte]; exact mapReplaceTyped_lookup_hit rc entries kVal vId hh
  · simp [hh, mapLookup, isetEq_refl]

private theorem mapDropAll_sub (rc : RcMap) (entries : List IsetMapEntry) :
    ∀ id, mapDropAll rc entries id = rc id - mapOwned entries id := by
  induction entries generalizing rc with
  | nil => intro id; simp [mapDropAll, mapOwned]
  | cons e rest ih =>
      intro id; simp only [mapDropAll, mapOwned, entryOwned]
      rw [ih, decOptRc_eval]; simp only [decRc]
      cases (id == e.keyId) <;> simp <;> omega

/-- Teardown of any RC-balanced `#iset` `Set`/`Map` leaves ZERO leaked allocations. -/
theorem mapDropAll_zero_leaks (rc : RcMap) (entries : List IsetMapEntry)
    (hex : RcExact rc entries) :
    ∀ id, mapDropAll rc entries id = 0 := by
  intro id; rw [mapDropAll_sub, hex id]; exact Nat.sub_self _

/-- Iterated overwrite of a single `#iset` key (models `test_c47_iset_map_overwrite_2000`). -/
def iteratedOverwrite (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (base : Nat) : Nat → RcMap × List IsetMapEntry
  | 0 => (rc, entries)
  | n + 1 =>
      let (rc1, es1) := iteratedOverwrite rc entries kVal base n
      mapSetTyped rc1 es1 (base + 10000 + n) kVal (some (base + n))

/-- Arbitrary `n` overwrites preserve `RcExact`, keep `length = 1`, and yield 0 leaks on drop. -/
theorem iterated_overwrite_zero_leaks (kVal : IntervalSetVal) (base n : Nat) :
    let init := mapSetTyped (fun _ => 0) [] 1 kVal (some 2)
    let final := iteratedOverwrite init.1 init.2 kVal base n
    RcExact final.1 final.2 ∧
    final.2.length = 1 ∧
    (∀ id, mapDropAll final.1 final.2 id = 0) := by
  let init := mapSetTyped (fun _ => 0) [] 1 kVal (some 2)
  have hInitEx : RcExact init.1 init.2 :=
    mapSetTyped_preserves_rcExact (fun _ => 0) [] 1 kVal (some 2) (fun _ => rfl)
  have hInitHas : HasKey init.2 kVal = true :=
    mapSetTyped_hasKey_self (fun _ => 0) [] 1 kVal (some 2)
  have hInitLen : init.2.length = 1 := by simp [init, mapSetTyped, HasKey]
  suffices h : ∀ m,
      let st := iteratedOverwrite init.1 init.2 kVal base m
      RcExact st.1 st.2 ∧ HasKey st.2 kVal = true ∧ st.2.length = 1 by
    have ⟨hex, _, hlen⟩ := h n
    exact ⟨hex, hlen, mapDropAll_zero_leaks _ _ hex⟩
  intro m
  induction m with
  | zero => exact ⟨hInitEx, hInitHas, hInitLen⟩
  | succ k ih =>
      obtain ⟨hex, hhas, hlen⟩ := ih
      simp only [iteratedOverwrite]
      exact ⟨mapSetTyped_preserves_rcExact _ _ _ _ _ hex,
             mapSetTyped_hasKey_self _ _ _ _ _,
             by rw [mapSetTyped_dedup_len _ _ _ _ _ hhas, hlen]⟩

/-- Negative control (pre-C47 untracked `#iset` value overwrite): leaks evicted value RC. -/
def mapReplaceUntracked (rc : RcMap) (entries : List IsetMapEntry)
    (kVal : IntervalSetVal) (newVal : Option Nat) : RcMap × List IsetMapEntry :=
  match entries with
  | [] => (rc, [])
  | e :: rest =>
      if isetEq e.keyVal kVal then
        (incOptRc rc newVal, { keyId := e.keyId, keyVal := e.keyVal, valId := newVal } :: rest)
      else
        let (rc', rest') := mapReplaceUntracked rc rest kVal newVal
        (rc', e :: rest')

theorem untracked_overwrite_leaks :
    let k : IntervalSetVal := [{ lo := 0, hi := 1 }]
    let init := mapSetTyped (fun _ => 0) [] 10 k (some 20)
    let after := mapReplaceUntracked init.1 init.2 k (some 30)
    after.1 20 = 1 ∧ mapOwned after.2 20 = 0 ∧ mapDropAll after.1 after.2 20 = 1 := by
  decide

/-- Negative control (pre-C47 pointer-identity comparison): fails to deduplicate equal `[0..=1]`. -/
def mapSetPtrIdentity (entries : List IsetMapEntry)
    (kId : Nat) (kVal : IntervalSetVal) (vId : Option Nat) : List IsetMapEntry :=
  if entries.any (fun e => e.keyId == kId) then entries
  else { keyId := kId, keyVal := kVal, valId := vId } :: entries

theorem ptr_identity_fails_dedup :
    let k : IntervalSetVal := [{ lo := 0, hi := 1 }]
    (mapSetPtrIdentity (mapSetPtrIdentity [] 100 k none) 200 k none).length = 2 := by
  decide

/-! ============================================================================
    PART 3: C47(b) — STATIC REJECTION OF `IntervalSet` / `Set` MIXED `.union`
    ============================================================================ -/

/-- Typechecking rule for `.union(recv, arg)` (`lower_builtins_ext.zed` C47). -/
def typecheckUnion (recvTy argTy : S1Type) : Option S1Type :=
  match recvTy, argTy with
  | .tIset, .tIset => some .tIset
  | .tSet e1, .tSet e2 => if e1.beq e2 then some (.tSet e1) else none
  | _, _ => none

theorem typecheckUnion_iset_set_rejected (e : S1Type) : typecheckUnion .tIset (.tSet e) = none := rfl
theorem typecheckUnion_set_iset_rejected (e : S1Type) : typecheckUnion (.tSet e) .tIset = none := rfl
theorem typecheckUnion_iset_iset_ok : typecheckUnion .tIset .tIset = some .tIset := rfl
theorem typecheckUnion_set_set_ok (e : S1Type) : typecheckUnion (.tSet e) (.tSet e) = some (.tSet e) := by
  simp [typecheckUnion, S1Type.beq_refl]

theorem typecheckUnion_sound {r a out : S1Type} (h : typecheckUnion r a = some out) :
    (r = .tIset ∧ a = .tIset ∧ out = .tIset) ∨
    (∃ e, r = .tSet e ∧ a = .tSet e ∧ out = .tSet e) := by
  cases r <;> cases a <;> simp [typecheckUnion] at h
  · exact Or.inl ⟨rfl, rfl, h.symm⟩
  · rename_i e1 e2
    cases hbeq : e1.beq e2
    · simp [hbeq] at h
    · simp [hbeq] at h
      have heq := (S1Type.beq_iff_eq e1 e2).mp hbeq
      subst heq; exact Or.inr ⟨e1, rfl, rfl, h.symm⟩

/-- Stage 1 expression fragment covering direct calls, struct fields, and helper boundaries. -/
inductive S1Expr where
  | eVar (v : Nat)
  | eIsetLit
  | eSetLit (elemTy : S1Type)
  | eField (obj : S1Expr) (fieldId : Nat)
  | eCall0 (fnId : Nat)
  | eCall2 (fnId : Nat) (a b : S1Expr)
  | eUnion (recv arg : S1Expr)

abbrev VarEnv := Nat → Option S1Type
abbrev StructEnv := Nat → Nat → Option S1Type
abbrev Fn0Env := Nat → Option S1Type
abbrev Fn2Env := Nat → Option (S1Type × S1Type × S1Type)

def inferExpr (vEnv : VarEnv) (sEnv : StructEnv) (f0Env : Fn0Env) (f2Env : Fn2Env) :
    S1Expr → Option S1Type
  | .eVar v => vEnv v
  | .eIsetLit => some .tIset
  | .eSetLit e => some (.tSet e)
  | .eField obj fid =>
      match inferExpr vEnv sEnv f0Env f2Env obj with
      | some (.tStruct sid) => sEnv sid fid
      | _ => none
  | .eCall0 fnId => f0Env fnId
  | .eCall2 fnId a b =>
      match f2Env fnId, inferExpr vEnv sEnv f0Env f2Env a, inferExpr vEnv sEnv f0Env f2Env b with
      | some (p1, p2, ret), some ta, some tb => if ta.beq p1 && tb.beq p2 then some ret else none
      | _, _, _ => none
  | .eUnion recv arg =>
      match inferExpr vEnv sEnv f0Env f2Env recv, inferExpr vEnv sEnv f0Env f2Env arg with
      | some tr, some ta => typecheckUnion tr ta
      | _, _ => none

/-- Universal boundary soundness: any `.union` mixing `#iset` and `#set(e)` is rejected. -/
theorem inferExpr_union_iset_set_rejected (vEnv : VarEnv) (sEnv : StructEnv)
    (f0Env : Fn0Env) (f2Env : Fn2Env) (r a : S1Expr) (e : S1Type)
    (hr : inferExpr vEnv sEnv f0Env f2Env r = some .tIset)
    (ha : inferExpr vEnv sEnv f0Env f2Env a = some (.tSet e)) :
    inferExpr vEnv sEnv f0Env f2Env (.eUnion r a) = none := by
  simp [inferExpr, hr, ha, typecheckUnion]

theorem inferExpr_union_set_iset_rejected (vEnv : VarEnv) (sEnv : StructEnv)
    (f0Env : Fn0Env) (f2Env : Fn2Env) (r a : S1Expr) (e : S1Type)
    (hr : inferExpr vEnv sEnv f0Env f2Env r = some (.tSet e))
    (ha : inferExpr vEnv sEnv f0Env f2Env a = some .tIset) :
    inferExpr vEnv sEnv f0Env f2Env (.eUnion r a) = none := by
  simp [inferExpr, hr, ha, typecheckUnion]

/-- Fixture: `struct Holder { 0: IntervalSet, 1: Set(int) }`, helpers `get_iset`/`get_set_int`,
    and `iset_union_typed(IntervalSet, IntervalSet) -> IntervalSet`. -/
def c47VarEnv : VarEnv := fun v => if v == 0 then some (.tStruct 1) else none
def c47StructEnv : StructEnv := fun sid fid =>
  if sid == 1 && fid == 0 then some .tIset
  else if sid == 1 && fid == 1 then some (.tSet .tInt) else none
def c47Fn0Env : Fn0Env := fun fnId =>
  if fnId == 0 then some .tIset else if fnId == 1 then some (.tSet .tInt) else none
def c47Fn2Env : Fn2Env := fun fnId =>
  if fnId == 0 then some (.tIset, .tIset, .tIset) else none

theorem c47_direct_mix_rejected :
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion .eIsetLit (.eSetLit .tInt)) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion (.eSetLit .tInt) .eIsetLit) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion .eIsetLit .eIsetLit) = some .tIset :=
  ⟨rfl, rfl, rfl⟩

theorem c47_struct_field_mix_rejected :
    let hIset := S1Expr.eField (.eVar 0) 0
    let hSetInt := S1Expr.eField (.eVar 0) 1
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion hIset hSetInt) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion hSetInt hIset) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion hIset .eIsetLit) = some .tIset ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion .eIsetLit hIset) = some .tIset :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem c47_helper_boundary_mix_rejected :
    let hIset := S1Expr.eField (.eVar 0) 0
    let getIset := S1Expr.eCall0 0
    let getSetInt := S1Expr.eCall0 1
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eCall2 0 hIset (.eSetLit .tInt)) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion getIset getSetInt) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eUnion getSetInt getIset) = none ∧
    inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env (.eCall2 0 hIset .eIsetLit) = some .tIset :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    PART 4: C48 — TYPED `ZSet` STATIC DISPATCH & SNIFFER ELIMINATION
    ============================================================================ -/

inductive BinOp where | opAdd | opSub | opMul | opLt | opEq
inductive DispatchTarget where | dtIntAdd | dtIntSub | dtIntMul | dtIntLt | dtZsetAdd | dtZsetSub | dtEq
inductive ZSetMethod where | mZsetCount | mZsetNegate | mZsetAdd | mZsetDistinct

/-- Static type-directed operator dispatch (`C48`). -/
def staticDispatchBinOp (op : BinOp) (lhs rhs : S1Type) : Option (DispatchTarget × S1Type) :=
  match op, lhs, rhs with
  | .opAdd, .tInt, .tInt => some (.dtIntAdd, .tInt)
  | .opAdd, .tZset, .tZset => some (.dtZsetAdd, .tZset)
  | .opSub, .tInt, .tInt => some (.dtIntSub, .tInt)
  | .opSub, .tZset, .tZset => some (.dtZsetSub, .tZset)
  | .opMul, .tInt, .tInt => some (.dtIntMul, .tInt)
  | .opLt, .tInt, .tInt => some (.dtIntLt, .tBool)
  | .opEq, t1, t2 => if t1.beq t2 then some (.dtEq, .tBool) else none
  | _, _, _ => none

/-- Static method dispatch for ZSet methods: strictly requires `#zset` receiver. -/
def staticDispatchZSetMethod (m : ZSetMethod) (recvTy : S1Type) : Option S1Type :=
  match m, recvTy with
  | .mZsetCount, .tZset => some .tInt
  | .mZsetNegate, .tZset => some .tZset
  | .mZsetAdd, .tZset => some .tZset
  | .mZsetDistinct, .tZset => some .tZset
  | _, _ => none

theorem c48_reject_zset_add_int : staticDispatchBinOp .opAdd .tZset .tInt = none := rfl
theorem c48_reject_int_add_zset : staticDispatchBinOp .opAdd .tInt .tZset = none := rfl
theorem c48_reject_zset_mul_int : staticDispatchBinOp .opMul .tZset .tInt = none := rfl
theorem c48_reject_zset_mul_zset : staticDispatchBinOp .opMul .tZset .tZset = none := rfl
theorem c48_reject_zset_lt_zset : staticDispatchBinOp .opLt .tZset .tZset = none := rfl
theorem c48_reject_arr_zset_count (e : S1Type) : staticDispatchZSetMethod .mZsetCount (.tArr e) = none := rfl
theorem c48_reject_int_zset_count : staticDispatchZSetMethod .mZsetCount .tInt = none := rfl
theorem c48_reject_any_zset_count : staticDispatchZSetMethod .mZsetCount .tAny = none := rfl
theorem c48_accept_zset_zset_count : staticDispatchZSetMethod .mZsetCount .tZset = some .tInt := rfl

theorem staticDispatchAdd_characterization {lhs rhs : S1Type} {dt : DispatchTarget} {out : S1Type}
    (h : staticDispatchBinOp .opAdd lhs rhs = some (dt, out)) :
    (lhs = .tInt ∧ rhs = .tInt ∧ dt = .dtIntAdd ∧ out = .tInt) ∨
    (lhs = .tZset ∧ rhs = .tZset ∧ dt = .dtZsetAdd ∧ out = .tZset) := by
  cases lhs <;> cases rhs <;> simp [staticDispatchBinOp] at h
  · exact Or.inl ⟨rfl, rfl, h.1.symm, h.2.symm⟩
  · exact Or.inr ⟨rfl, rfl, h.1.symm, h.2.symm⟩

inductive RtVal where
  | vInt (n : Int)
  | vZset (addr : Nat) (weights : List (Int × Int))

def ValHasType : RtVal → S1Type → Prop
  | .vInt _, .tInt => True
  | .vZset _ _, .tZset => True
  | _, _ => False

def zsetMerge (a b : List (Int × Int)) : List (Int × Int) := a ++ b

/-- C48 static execution of `+`: zero sniffer table, direct `iadd` or `s1_zset_add`. -/
def evalAddStatic (dt : DispatchTarget) (a b : RtVal) : Option RtVal :=
  match dt, a, b with
  | .dtIntAdd, .vInt x, .vInt y => some (.vInt (x + y))
  | .dtZsetAdd, .vZset p1 w1, .vZset p2 w2 => some (.vZset (p1 + p2 + 1) (zsetMerge w1 w2))
  | _, _, _ => none

/-- Constant O(1) cost for statically dispatched `#int + #int`, independent of live ZSet count. -/
def staticIntAddCost (_liveZsetCount : Nat) : Nat := 1

theorem staticIntAddCost_const (k1 k2 : Nat) :
    staticIntAddCost k1 = staticIntAddCost k2 ∧ staticIntAddCost k1 = 1 :=
  ⟨rfl, rfl⟩

/-- Progress & type preservation for statically dispatched `a + b` on `#int` and `#zset`. -/
theorem evalAddStatic_sound {lhs rhs out : S1Type} {dt : DispatchTarget} {a b : RtVal}
    (hdisp : staticDispatchBinOp .opAdd lhs rhs = some (dt, out))
    (ha : ValHasType a lhs) (hb : ValHasType b rhs) :
    ∃ res, evalAddStatic dt a b = some res ∧ ValHasType res out := by
  rcases staticDispatchAdd_characterization hdisp with ⟨hl, hr, hdt, hout⟩ | ⟨hl, hr, hdt, hout⟩
  · subst hl; subst hr; subst hdt; subst hout
    cases a with
    | vInt x => cases b with | vInt y => exact ⟨.vInt (x + y), rfl, trivial⟩ | vZset _ _ => cases hb
    | vZset _ _ => cases ha
  · subst hl; subst hr; subst hdt; subst hout
    cases a with
    | vInt _ => cases ha
    | vZset p1 w1 =>
        cases b with
        | vInt _ => cases hb
        | vZset p2 w2 => exact ⟨.vZset (p1 + p2 + 1) (zsetMerge w1 w2), rfl, trivial⟩

/-- Legacy pre-C48 runtime ZSet address-sniffer table (`List Nat` of live ZSet heap addresses). -/
abbrev SnifferTable := List Nat

def snifferHasAddr : SnifferTable → Nat → Bool
  | [], _ => false
  | p :: rest, addr => (p == addr) || snifferHasAddr rest addr

inductive SnifferOutcome where
  | snifInt (n : Int)
  | snifZset (weights : List (Int × Int))
  | snifFalseAliasFault

def evalAddSniffer (tbl : SnifferTable) (a b : RtVal) : SnifferOutcome :=
  match a, b with
  | .vInt x, .vInt y =>
      if (0 ≤ x && snifferHasAddr tbl x.toNat) || (0 ≤ y && snifferHasAddr tbl y.toNat) then
        .snifFalseAliasFault
      else .snifInt (x + y)
  | .vZset _ w1, .vZset _ w2 => .snifZset (zsetMerge w1 w2)
  | _, _ => .snifFalseAliasFault

def snifferAddCost (tbl : SnifferTable) : Nat := 1 + tbl.length

/-- Negative control: legacy sniffer false-aliases any integer equal to a live ZSet heap address `p`. -/
theorem sniffer_false_aliasing_bug (p : Nat) (rest : SnifferTable) (y : Int) :
    evalAddSniffer (p :: rest) (.vInt (Int.ofNat p)) (.vInt y) = .snifFalseAliasFault := by
  simp [evalAddSniffer, snifferHasAddr]

/-- C48 static dispatch eliminates false aliasing and preserves O(1) fast-path integer arithmetic. -/
theorem static_add_zero_false_aliasing (p : Nat) (tbl : SnifferTable) (y : Int) :
    staticDispatchBinOp .opAdd .tInt .tInt = some (.dtIntAdd, .tInt) ∧
    evalAddStatic .dtIntAdd (.vInt (Int.ofNat p)) (.vInt y) = some (.vInt (Int.ofNat p + y)) ∧
    staticIntAddCost tbl.length = 1 :=
  ⟨rfl, rfl, rfl⟩

theorem static_add_strictly_faster_than_sniffer (tbl : SnifferTable) (hne : tbl.length ≥ 1) :
    staticIntAddCost tbl.length < snifferAddCost tbl := by
  simp only [staticIntAddCost, snifferAddCost]; omega

/-! ============================================================================
    PART 5: MASTER COMBINED SOUNDNESS THEOREM (`C47` + `C48`)
    ============================================================================ -/

/-- Master C47 + C48 soundness theorem uniting `#iset` RC/deduplication/union rejection
    and sniffer-free `#zset` static operator/method dispatch. -/
theorem master_c47_c48_typed_iset_zset_sound
    (e : S1Type) (kVal : IntervalSetVal) (base n p : Nat) (tbl : SnifferTable) (y : Int) :
    (S1Type.tIset ≠ S1Type.tSet e ∧ S1Type.tIset ≠ S1Type.tZset ∧
     S1Type.tZset ≠ S1Type.tInt ∧ S1Type.tZset ≠ S1Type.tAny ∧
     s1MapKeyKind .tIset = .kGenericRc ∧ s1TyIsRc .tIset = true ∧
     s1MapKeyKind .tZset = .kGenericRc ∧ s1TyIsRc .tZset = true) ∧
    (let init := mapSetTyped (fun _ => 0) [] 1 kVal (some 2)
     let final := iteratedOverwrite init.1 init.2 kVal base n
     RcExact final.1 final.2 ∧ final.2.length = 1 ∧
     (∀ id, mapDropAll final.1 final.2 id = 0)) ∧
    (typecheckUnion .tIset (.tSet e) = none ∧ typecheckUnion (.tSet e) .tIset = none ∧
     inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env
       (.eUnion (.eField (.eVar 0) 0) (.eField (.eVar 0) 1)) = none ∧
     inferExpr c47VarEnv c47StructEnv c47Fn0Env c47Fn2Env
       (.eCall2 0 (.eField (.eVar 0) 0) (.eSetLit .tInt)) = none) ∧
    (evalAddStatic .dtIntAdd (.vInt (Int.ofNat p)) (.vInt y) = some (.vInt (Int.ofNat p + y)) ∧
     staticIntAddCost tbl.length = 1 ∧
     staticDispatchBinOp .opAdd .tZset .tInt = none ∧
     staticDispatchBinOp .opMul .tZset .tInt = none ∧
     staticDispatchBinOp .opLt .tZset .tZset = none ∧
     staticDispatchZSetMethod .mZsetCount (.tArr e) = none) :=
  ⟨⟨tIset_ne_tSet e, tIset_ne_tZset, tZset_ne_tInt, tZset_ne_tAny,
    rfl, rfl, rfl, rfl⟩,
   iterated_overwrite_zero_leaks kVal base n,
   ⟨rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end ZedVerify.Stage1C47C48TypedIsetZSetSound
