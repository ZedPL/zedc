/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Pure Immutable Map/Array Lookup CSE, Load-Forwarding, and
  Dense Bounded Integer-Keyed Histogram/Reducer Specialization Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module:     verify/lean/DirectIndexMapHistSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_gvn_cse.zed
        (pure lookup CSE, dominator-path load elision, `@cryptosafe` gate)
    - zed/selfhost/opt/map_query_fuse.zed
        (exact-key MapSet/MapRemove query forwarding, `#notFound`-safe folding)
    - zed/selfhost/opt/const_map_lower.zed
        (bounded integer-keyed map lowering, `@cryptosafe` non-interference gate)
    - zed/selfhost/stage1_driver/rt_shim.c
        (`s1_arr_get_checked`, `s1_arr_set_checked`, `s1_map_len`, immutable COW semantics)

  Standalone pure-core Lean 4.36.0 (`Init` only, zero external libraries),
  verified under `lean --trust=0 -DwarningAsError=true` with zero unproven
  assumptions, zero trusted-kernel escapes, and zero compiler warnings.

  Contents:
    Part 1 — Pure Immutable Maps, Arrays, and Algebraic Lookup/Update Laws
    Part 2 — Pure Immutable SSA IR and Deterministic Operational Semantics
    Part 3 — Pure Immutable Map/Array Lookup CSE Soundness
    Part 4 — Immutable Map and Array Load-Forwarding (STLF) & Pass Composition
    Part 5 — Dense Bounded Integer-Keyed Direct-Index Map Specialization Soundness
    Part 6 — Dense Bounded Histogram & Commutative-Monoid Reducer Specialization
    Part 7 — `@cryptosafe` Constant-Time Address-Trace Non-Interference Gate
    Part 8 — Negative Counterexample & Boundary Necessity Theorems
    Part 9 — Executable Kernel-Checked Positive Witnesses
-/

namespace ZedVerify.DirectIndexMapHistSound

/-! ============================================================================
    Part 1: Pure Immutable Maps, Arrays, and Algebraic Lookup/Update Laws
    ============================================================================ -/

/-- Result of looking up a key in an immutable map (mirrors Zed `V | #notFound`). -/
inductive LookupRes where
  | found (v : Int)
  | notFound
  deriving DecidableEq, Repr

/-- Result of indexing an immutable array (mirrors Zed `V | #outOfBounds`). -/
inductive ArrRes where
  | ok (v : Int)
  | oob
  deriving DecidableEq, Repr

/-- Pure immutable integer-to-integer map represented as a head-wins association list. -/
abbrev ImmMap := List (Int × Int)

/-- Empty immutable map. -/
def mapEmpty : ImmMap := []

/-- Pure immutable map lookup (head-wins). -/
def mapGet : ImmMap → Int → LookupRes
  | [], _ => .notFound
  | (k', v) :: rest, k => if k' == k then .found v else mapGet rest k

/-- Pure immutable map lookup with a default value on `#notFound`. -/
def mapGetOr (m : ImmMap) (k : Int) (defVal : Int) : Int :=
  match mapGet m k with
  | .found v => v
  | .notFound => defVal

/-- Pure immutable map membership test. -/
def mapContains (m : ImmMap) (k : Int) : Bool :=
  match mapGet m k with
  | .found _ => true
  | .notFound => false

/-- Pure immutable map update (returns a new map without mutating the input). -/
def mapSet (m : ImmMap) (k : Int) (v : Int) : ImmMap :=
  (k, v) :: m

/-- Pure immutable map key removal (removes all bindings for `k`). -/
def mapRemove (m : ImmMap) (k : Int) : ImmMap :=
  m.filter (fun p => p.1 != k)

/-- All keys bound in `m` satisfy predicate `P`. -/
def mapKeysSat (P : Int → Prop) (m : ImmMap) : Prop :=
  ∀ k v, mapGet m k = .found v → P k

theorem mapGet_empty (k : Int) : mapGet mapEmpty k = .notFound := rfl

theorem mapGetOr_empty (k defVal : Int) : mapGetOr mapEmpty k defVal = defVal := rfl

theorem mapContains_empty (k : Int) : mapContains mapEmpty k = false := rfl

theorem mapGet_set_eq (m : ImmMap) (k v : Int) :
    mapGet (mapSet m k v) k = .found v := by
  simp [mapSet, mapGet]

theorem mapGet_set_ne (m : ImmMap) (k1 k2 v : Int) (hne : k1 ≠ k2) :
    mapGet (mapSet m k1 v) k2 = mapGet m k2 := by
  have hbeq : (k1 == k2) = false := beq_false_of_ne hne
  simp [mapSet, mapGet, hbeq]

theorem mapGetOr_set_eq (m : ImmMap) (k v defVal : Int) :
    mapGetOr (mapSet m k v) k defVal = v := by
  simp [mapGetOr, mapGet_set_eq]

theorem mapGetOr_set_ne (m : ImmMap) (k1 k2 v defVal : Int) (hne : k1 ≠ k2) :
    mapGetOr (mapSet m k1 v) k2 defVal = mapGetOr m k2 defVal := by
  simp [mapGetOr, mapGet_set_ne m k1 k2 v hne]

theorem mapContains_set_eq (m : ImmMap) (k v : Int) :
    mapContains (mapSet m k v) k = true := by
  simp [mapContains, mapGet_set_eq]

theorem mapContains_set_ne (m : ImmMap) (k1 k2 v : Int) (hne : k1 ≠ k2) :
    mapContains (mapSet m k1 v) k2 = mapContains m k2 := by
  simp [mapContains, mapGet_set_ne m k1 k2 v hne]

theorem mapGet_remove_eq (m : ImmMap) (k : Int) :
    mapGet (mapRemove m k) k = .notFound := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    by_cases h : k' = k
    · subst h
      simp [mapRemove]
      exact ih
    · have hne : (k' != k) = true := by
        simp [bne, beq_false_of_ne h]
      have hbeq : (k' == k) = false := beq_false_of_ne h
      simp [mapRemove, hne, mapGet, hbeq]
      exact ih

theorem mapGet_remove_ne (m : ImmMap) (k1 k2 : Int) (hne : k1 ≠ k2) :
    mapGet (mapRemove m k1) k2 = mapGet m k2 := by
  induction m with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    by_cases h1 : k' = k1
    · subst h1
      have hbeq : (k' == k2) = false := beq_false_of_ne hne
      simp [mapRemove, mapGet, hbeq]
      exact ih
    · have hbne : (k' != k1) = true := by
        simp [bne, beq_false_of_ne h1]
      by_cases h2 : k' = k2
      · subst h2
        simp [mapRemove, hbne, mapGet]
      · have hbeq : (k' == k2) = false := beq_false_of_ne h2
        simp [mapRemove, hbne, mapGet, hbeq]
        exact ih

theorem mapContains_remove_eq (m : ImmMap) (k : Int) :
    mapContains (mapRemove m k) k = false := by
  simp [mapContains, mapGet_remove_eq]

theorem mapContains_remove_ne (m : ImmMap) (k1 k2 : Int) (hne : k1 ≠ k2) :
    mapContains (mapRemove m k1) k2 = mapContains m k2 := by
  simp [mapContains, mapGet_remove_ne m k1 k2 hne]

theorem mapKeysSat_empty (P : Int → Prop) : mapKeysSat P mapEmpty := by
  intro k v h
  simp [mapEmpty, mapGet] at h

theorem mapKeysSat_set {P : Int → Prop} {m : ImmMap} {k v : Int}
    (hm : mapKeysSat P m) (hk : P k) : mapKeysSat P (mapSet m k v) := by
  intro k' v' hget
  by_cases heq : k = k'
  · subst heq
    exact hk
  · rw [mapGet_set_ne m k k' v heq] at hget
    exact hm k' v' hget

theorem mapKeysSat_remove {P : Int → Prop} {m : ImmMap} {k : Int}
    (hm : mapKeysSat P m) : mapKeysSat P (mapRemove m k) := by
  intro k' v' hget
  by_cases heq : k = k'
  · subst heq
    rw [mapGet_remove_eq] at hget
    cases hget
  · rw [mapGet_remove_ne m k k' heq] at hget
    exact hm k' v' hget

/-- Pure immutable flat integer array. -/
abbrev ImmArr := List Int

/-- Pure list-element lookup by `Nat` index with explicit default. -/
def listGetD (xs : List α) (i : Nat) (d : α) : α :=
  match xs, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: rest, n + 1 => listGetD rest n d

/-- Pure list-element update by `Nat` index (no-op if out of bounds). -/
def listSet (xs : List α) (i : Nat) (v : α) : List α :=
  match xs, i with
  | [], _ => []
  | _ :: rest, 0 => v :: rest
  | x :: rest, n + 1 => x :: listSet rest n v

theorem listSet_length (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ n => simp [listSet, ih]

theorem listGetD_set_eq (xs : List α) (i : Nat) (v d : α) (hlt : i < xs.length) :
    listGetD (listSet xs i v) i d = v := by
  induction xs generalizing i with
  | nil => cases hlt
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ n =>
      simp [listSet, listGetD]
      exact ih n (Nat.lt_of_succ_lt_succ hlt)

theorem listGetD_set_ne (xs : List α) (i j : Nat) (v d : α) (hne : i ≠ j) :
    listGetD (listSet xs i v) j d = listGetD xs j d := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m =>
        simp [listSet, listGetD]
        exact ih n m (fun h => hne (congrArg Nat.succ h))

theorem listGetD_replicate (n : Nat) (v d : α) (i : Nat) (hlt : i < n) :
    listGetD (List.replicate n v) i d = v := by
  induction n generalizing i with
  | zero => cases hlt
  | succ m ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp [List.replicate, listGetD]
      exact ih k (Nat.lt_of_succ_lt_succ hlt)

/-- Checked array read (mirrors `s1_arr_get_checked`). -/
def arrGet (a : ImmArr) (idx : Int) : ArrRes :=
  if idx < 0 then .oob
  else
    let i := idx.toNat
    if i < a.length then .ok (listGetD a i 0) else .oob

/-- Checked array update returning `some a'` when in-bounds, `none` on OOB. -/
def arrSet (a : ImmArr) (idx : Int) (v : Int) : Option ImmArr :=
  if idx < 0 then none
  else
    let i := idx.toNat
    if i < a.length then some (listSet a i v) else none

/-- Array length as `Int`. -/
def arrLen (a : ImmArr) : Int := Int.ofNat a.length

theorem arrGet_oob_neg (a : ImmArr) (idx : Int) (hneg : idx < 0) :
    arrGet a idx = .oob := by
  simp [arrGet, hneg]

theorem arrSet_oob_neg (a : ImmArr) (idx v : Int) (hneg : idx < 0) :
    arrSet a idx v = none := by
  simp [arrSet, hneg]

theorem arrSet_preserves_len {a a' : ImmArr} {idx v : Int}
    (h : arrSet a idx v = some a') : a'.length = a.length := by
  unfold arrSet at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with heq
      rw [← heq]
      exact listSet_length a idx.toNat v
    · cases h

theorem arrSet_preserves_arrLen {a a' : ImmArr} {idx v : Int}
    (h : arrSet a idx v = some a') : arrLen a' = arrLen a := by
  simp [arrLen, arrSet_preserves_len h]

theorem arrGet_set_eq {a a' : ImmArr} {idx v : Int}
    (h : arrSet a idx v = some a') : arrGet a' idx = .ok v := by
  unfold arrSet at h
  split at h
  · cases h
  · rename_i hnn
    dsimp only at h
    split at h
    · rename_i hlt
      injection h with heq
      rw [← heq]
      unfold arrGet
      simp [hnn, listSet_length, hlt, listGetD_set_eq a idx.toNat v 0 hlt]
    · cases h

theorem arrGet_set_ne {a a' : ImmArr} {i1 i2 v : Int}
    (h : arrSet a i1 v = some a') (hne : i1 ≠ i2) :
    arrGet a' i2 = arrGet a i2 := by
  unfold arrSet at h
  split at h
  · cases h
  · rename_i hnn1
    dsimp only at h
    split at h
    · rename_i hlt1
      injection h with heq
      rw [← heq]
      unfold arrGet
      by_cases hneg2 : i2 < 0
      · simp [hneg2]
      · simp [hneg2, listSet_length]
        have hnatNe : i1.toNat ≠ i2.toNat := by omega
        split
        · simp [listGetD_set_ne a i1.toNat i2.toNat v 0 hnatNe]
        · rfl
    · cases h

/-! ============================================================================
    Part 2: Pure Immutable SSA IR and Deterministic Operational Semantics
    ============================================================================ -/

/-- Virtual register identifier. -/
abbrev VReg := Nat

/-- Tagged runtime values in the pure immutable SSA IR. -/
inductive ValObj where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vMap (m : ImmMap)
  | vArr (a : ImmArr)
  | vLookup (r : LookupRes)
  | vArrRes (r : ArrRes)
  deriving DecidableEq, Repr

/-- Register environment mapping virtual registers to runtime values. -/
abbrev Env := VReg → Option ValObj

/-- Update a single virtual register in `env`. -/
def envSet (env : Env) (r : VReg) (v : ValObj) : Env :=
  fun x => if x == r then some v else env x

theorem envSet_eq (env : Env) (r : VReg) (v : ValObj) :
    envSet env r v r = some v := by
  simp [envSet]

theorem envSet_ne (env : Env) (r x : VReg) (v : ValObj) (hne : x ≠ r) :
    envSet env r v x = env x := by
  have hbeq : (x == r) = false := beq_false_of_ne hne
  simp [envSet, hbeq]

/-- Pure immutable SSA IR instructions covering integer, map, and array operations. -/
inductive Instr where
  | constInt (dst : VReg) (n : Int)
  | constBool (dst : VReg) (b : Bool)
  | constLookupNotFound (dst : VReg)
  | copy (dst src : VReg)
  | wrapFound (dst src : VReg)
  | wrapArrOk (dst src : VReg)
  | add (dst lhs rhs : VReg)
  | mapEmpty (dst : VReg)
  | mapSet (dst m k v : VReg)
  | mapRemove (dst m k : VReg)
  | mapGet (dst m k : VReg)
  | mapContains (dst m k : VReg)
  | arrMake (dst len initVal : VReg)
  | arrSet (dst a idx v : VReg)
  | arrGet (dst a idx : VReg)
  | arrLen (dst a : VReg)
  deriving DecidableEq, Repr

/-- Destination register written by an instruction. -/
def Instr.dst : Instr → VReg
  | .constInt d _ => d
  | .constBool d _ => d
  | .constLookupNotFound d => d
  | .copy d _ => d
  | .wrapFound d _ => d
  | .wrapArrOk d _ => d
  | .add d _ _ => d
  | .mapEmpty d => d
  | .mapSet d _ _ _ => d
  | .mapRemove d _ _ => d
  | .mapGet d _ _ => d
  | .mapContains d _ _ => d
  | .arrMake d _ _ => d
  | .arrSet d _ _ _ => d
  | .arrGet d _ _ => d
  | .arrLen d _ => d

/-- Single-instruction deterministic big-step evaluation (`none` = trap / type error / OOB). -/
def evalInstr (env : Env) : Instr → Option Env
  | .constInt d n => some (envSet env d (.vInt n))
  | .constBool d b => some (envSet env d (.vBool b))
  | .constLookupNotFound d => some (envSet env d (.vLookup .notFound))
  | .copy d s =>
    match env s with
    | some v => some (envSet env d v)
    | none => none
  | .wrapFound d s =>
    match env s with
    | some (.vInt n) => some (envSet env d (.vLookup (.found n)))
    | _ => none
  | .wrapArrOk d s =>
    match env s with
    | some (.vInt n) => some (envSet env d (.vArrRes (.ok n)))
    | _ => none
  | .add d x y =>
    match env x, env y with
    | some (.vInt a), some (.vInt b) => some (envSet env d (.vInt (a + b)))
    | _, _ => none
  | .mapEmpty d => some (envSet env d (.vMap mapEmpty))
  | .mapSet d m k v =>
    match env m, env k, env v with
    | some (.vMap mp), some (.vInt kv), some (.vInt vv) =>
      some (envSet env d (.vMap (mapSet mp kv vv)))
    | _, _, _ => none
  | .mapRemove d m k =>
    match env m, env k with
    | some (.vMap mp), some (.vInt kv) =>
      some (envSet env d (.vMap (mapRemove mp kv)))
    | _, _ => none
  | .mapGet d m k =>
    match env m, env k with
    | some (.vMap mp), some (.vInt kv) =>
      some (envSet env d (.vLookup (mapGet mp kv)))
    | _, _ => none
  | .mapContains d m k =>
    match env m, env k with
    | some (.vMap mp), some (.vInt kv) =>
      some (envSet env d (.vBool (mapContains mp kv)))
    | _, _ => none
  | .arrMake d len initVal =>
    match env len, env initVal with
    | some (.vInt n), some (.vInt iv) =>
      if n < 0 then none
      else some (envSet env d (.vArr (List.replicate n.toNat iv)))
    | _, _ => none
  | .arrSet d a idx v =>
    match env a, env idx, env v with
    | some (.vArr arr), some (.vInt iv), some (.vInt vv) =>
      match arrSet arr iv vv with
      | some arr' => some (envSet env d (.vArr arr'))
      | none => none
    | _, _, _ => none
  | .arrGet d a idx =>
    match env a, env idx with
    | some (.vArr arr), some (.vInt iv) =>
      some (envSet env d (.vArrRes (arrGet arr iv)))
    | _, _ => none
  | .arrLen d a =>
    match env a with
    | some (.vArr arr) => some (envSet env d (.vInt (arrLen arr)))
    | _ => none

/-- Sequential block evaluation. -/
def evalBlock (env : Env) : List Instr → Option Env
  | [] => some env
  | i :: rest =>
    match evalInstr env i with
    | some env' => evalBlock env' rest
    | none => none

/-- Every instruction modifies at most its own destination register `i.dst`. -/
theorem evalInstr_preserves_other {env env' : Env} {i : Instr} {r : VReg}
    (heval : evalInstr env i = some env') (hne : r ≠ i.dst) :
    env' r = env r := by
  cases i with
  | constInt d n =>
    simp [evalInstr] at heval; subst heval
    exact envSet_ne env d r (.vInt n) hne
  | constBool d b =>
    simp [evalInstr] at heval; subst heval
    exact envSet_ne env d r (.vBool b) hne
  | constLookupNotFound d =>
    simp [evalInstr] at heval; subst heval
    exact envSet_ne env d r (.vLookup .notFound) hne
  | copy d s =>
    simp [evalInstr] at heval
    cases hs : env s with
    | none => simp [hs] at heval
    | some v =>
      simp [hs] at heval; subst heval
      exact envSet_ne env d r v hne
  | wrapFound d s =>
    simp [evalInstr] at heval
    cases hs : env s with
    | none => simp [hs] at heval
    | some v =>
      cases v with
      | vInt n =>
        simp [hs] at heval; subst heval
        exact envSet_ne env d r (.vLookup (.found n)) hne
      | _ => simp [hs] at heval
  | wrapArrOk d s =>
    simp [evalInstr] at heval
    cases hs : env s with
    | none => simp [hs] at heval
    | some v =>
      cases v with
      | vInt n =>
        simp [hs] at heval; subst heval
        exact envSet_ne env d r (.vArrRes (.ok n)) hne
      | _ => simp [hs] at heval
  | add d x y =>
    simp [evalInstr] at heval
    cases hx : env x with
    | none => simp [hx] at heval
    | some vx =>
      cases vx with
      | vInt a =>
        cases hy : env y with
        | none => simp [hx, hy] at heval
        | some vy =>
          cases vy with
          | vInt b =>
            simp [hx, hy] at heval; subst heval
            exact envSet_ne env d r (.vInt (a + b)) hne
          | _ => simp [hx, hy] at heval
      | _ => simp [hx] at heval
  | mapEmpty d =>
    simp [evalInstr] at heval; subst heval
    exact envSet_ne env d r (.vMap mapEmpty) hne
  | mapSet d m k v =>
    simp [evalInstr] at heval
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases vm with
      | vMap mp =>
        cases hk : env k with
        | none => simp [hm, hk] at heval
        | some vk =>
          cases vk with
          | vInt kv =>
            cases hv : env v with
            | none => simp [hm, hk, hv] at heval
            | some vv =>
              cases vv with
              | vInt val =>
                simp [hm, hk, hv] at heval; subst heval
                exact envSet_ne env d r (.vMap (mapSet mp kv val)) hne
              | _ => simp [hm, hk, hv] at heval
          | _ => simp [hm, hk] at heval
      | _ => simp [hm] at heval
  | mapRemove d m k =>
    simp [evalInstr] at heval
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases vm with
      | vMap mp =>
        cases hk : env k with
        | none => simp [hm, hk] at heval
        | some vk =>
          cases vk with
          | vInt kv =>
            simp [hm, hk] at heval; subst heval
            exact envSet_ne env d r (.vMap (mapRemove mp kv)) hne
          | _ => simp [hm, hk] at heval
      | _ => simp [hm] at heval
  | mapGet d m k =>
    simp [evalInstr] at heval
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases vm with
      | vMap mp =>
        cases hk : env k with
        | none => simp [hm, hk] at heval
        | some vk =>
          cases vk with
          | vInt kv =>
            simp [hm, hk] at heval; subst heval
            exact envSet_ne env d r (.vLookup (mapGet mp kv)) hne
          | _ => simp [hm, hk] at heval
      | _ => simp [hm] at heval
  | mapContains d m k =>
    simp [evalInstr] at heval
    cases hm : env m with
    | none => simp [hm] at heval
    | some vm =>
      cases vm with
      | vMap mp =>
        cases hk : env k with
        | none => simp [hm, hk] at heval
        | some vk =>
          cases vk with
          | vInt kv =>
            simp [hm, hk] at heval; subst heval
            exact envSet_ne env d r (.vBool (mapContains mp kv)) hne
          | _ => simp [hm, hk] at heval
      | _ => simp [hm] at heval
  | arrMake d len initVal =>
    simp [evalInstr] at heval
    cases hl : env len with
    | none => simp [hl] at heval
    | some vl =>
      cases vl with
      | vInt n =>
        cases hi : env initVal with
        | none => simp [hl, hi] at heval
        | some vi =>
          cases vi with
          | vInt iv =>
            simp [hl, hi] at heval
            rcases heval with ⟨_, heq⟩; subst heq
            exact envSet_ne env d r (.vArr (List.replicate n.toNat iv)) hne
          | _ => simp [hl, hi] at heval
      | _ => simp [hl] at heval
  | arrSet d a idx v =>
    simp [evalInstr] at heval
    cases ha : env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | vArr arr =>
        cases hi : env idx with
        | none => simp [ha, hi] at heval
        | some vi =>
          cases vi with
          | vInt iv =>
            cases hv : env v with
            | none => simp [ha, hi, hv] at heval
            | some vv =>
              cases vv with
              | vInt val =>
                simp [ha, hi, hv] at heval
                cases hset : arrSet arr iv val with
                | none => simp [hset] at heval
                | some arr' =>
                  simp [hset] at heval; subst heval
                  exact envSet_ne env d r (.vArr arr') hne
              | _ => simp [ha, hi, hv] at heval
          | _ => simp [ha, hi] at heval
      | _ => simp [ha] at heval
  | arrGet d a idx =>
    simp [evalInstr] at heval
    cases ha : env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | vArr arr =>
        cases hi : env idx with
        | none => simp [ha, hi] at heval
        | some vi =>
          cases vi with
          | vInt iv =>
            simp [ha, hi] at heval; subst heval
            exact envSet_ne env d r (.vArrRes (arrGet arr iv)) hne
          | _ => simp [ha, hi] at heval
      | _ => simp [ha] at heval
  | arrLen d a =>
    simp [evalInstr] at heval
    cases ha : env a with
    | none => simp [ha] at heval
    | some va =>
      cases va with
      | vArr arr =>
        simp [ha] at heval; subst heval
        exact envSet_ne env d r (.vInt (arrLen arr)) hne
      | _ => simp [ha] at heval

/-! ============================================================================
    Part 3: Pure Immutable Map/Array Lookup CSE Soundness
    ============================================================================ -/

/-- Pure lookup expression keys tracked by the CSE pass. -/
inductive CseKey where
  | kMapGet (m k : VReg)
  | kMapContains (m k : VReg)
  | kArrGet (a i : VReg)
  | kArrLen (a : VReg)
  deriving DecidableEq, Repr

/-- Pure evaluation of a `CseKey` in environment `env`. -/
def evalCseKey (env : Env) : CseKey → Option ValObj
  | .kMapGet m k =>
    match env m, env k with
    | some (.vMap mp), some (.vInt kv) => some (.vLookup (mapGet mp kv))
    | _, _ => none
  | .kMapContains m k =>
    match env m, env k with
    | some (.vMap mp), some (.vInt kv) => some (.vBool (mapContains mp kv))
    | _, _ => none
  | .kArrGet a i =>
    match env a, env i with
    | some (.vArr arr), some (.vInt iv) => some (.vArrRes (arrGet arr iv))
    | _, _ => none
  | .kArrLen a =>
    match env a with
    | some (.vArr arr) => some (.vInt (arrLen arr))
    | _ => none

/-- Whether a `CseKey` mentions register `r`. -/
def CseKey.mentions (r : VReg) : CseKey → Bool
  | .kMapGet m k => m == r || k == r
  | .kMapContains m k => m == r || k == r
  | .kArrGet a i => a == r || i == r
  | .kArrLen a => a == r

/-- Available-expression table for pure immutable lookups. -/
abbrev CseTable := List (CseKey × VReg)

/-- Lookup a cached register for `key`. -/
def cseLookup : CseTable → CseKey → Option VReg
  | [], _ => none
  | (k, r) :: rest, key => if k == key then some r else cseLookup rest key

/-- Invalidate all CSE entries that depend on or cache into overwritten register `d`. -/
def cseKill (d : VReg) (tbl : CseTable) : CseTable :=
  tbl.filter (fun p => !(p.1.mentions d) && p.2 != d)

/-- Record a newly computed lookup `(key, d)` if `key` does not depend on `d` (non-self-clobber). -/
def cseRecord (key : CseKey) (d : VReg) (tbl : CseTable) : CseTable :=
  let killed := cseKill d tbl
  if key.mentions d then killed else (key, d) :: killed

/-- Semantic invariant of the CSE table relative to `env`:
    every entry `(key, r)` evaluates to `some v` and `env r = some v`. -/
def CseInv (env : Env) (tbl : CseTable) : Prop :=
  ∀ key r, (key, r) ∈ tbl → ∃ v, evalCseKey env key = some v ∧ env r = some v

theorem cseInv_nil (env : Env) : CseInv env [] := by
  intro key r h
  cases h

theorem cseLookup_mem {tbl : CseTable} {key : CseKey} {r : VReg}
    (h : cseLookup tbl key = some r) : (key, r) ∈ tbl := by
  induction tbl with
  | nil => simp [cseLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨k', r'⟩
    simp [cseLookup] at h
    split at h
    · rename_i heq
      injection h with hr
      subst heq; subst hr
      exact List.Mem.head tl
    · exact List.Mem.tail (k', r') (ih h)

theorem evalCseKey_eq_of_not_mentions {env env' : Env} {d : VReg} {key : CseKey}
    (hpres : ∀ r, r ≠ d → env' r = env r)
    (hnm : key.mentions d = false) :
    evalCseKey env' key = evalCseKey env key := by
  cases key with
  | kMapGet m k =>
    simp [CseKey.mentions] at hnm
    have hm : env' m = env m := hpres m hnm.1
    have hk : env' k = env k := hpres k hnm.2
    simp [evalCseKey, hm, hk]
  | kMapContains m k =>
    simp [CseKey.mentions] at hnm
    have hm : env' m = env m := hpres m hnm.1
    have hk : env' k = env k := hpres k hnm.2
    simp [evalCseKey, hm, hk]
  | kArrGet a i =>
    simp [CseKey.mentions] at hnm
    have ha : env' a = env a := hpres a hnm.1
    have hi : env' i = env i := hpres i hnm.2
    simp [evalCseKey, ha, hi]
  | kArrLen a =>
    simp [CseKey.mentions] at hnm
    have ha : env' a = env a := hpres a hnm
    simp [evalCseKey, ha]

theorem cseInv_kill_preserved {env env' : Env} {i : Instr} {tbl : CseTable}
    (hinv : CseInv env tbl) (heval : evalInstr env i = some env') :
    CseInv env' (cseKill i.dst tbl) := by
  intro key r hmem
  rw [cseKill, List.mem_filter] at hmem
  rcases hmem with ⟨hmemTbl, hpred⟩
  simp at hpred
  rcases hpred with ⟨hnm, hne⟩
  rcases hinv key r hmemTbl with ⟨v, hkey, hr⟩
  refine ⟨v, ?_, ?_⟩
  · rw [evalCseKey_eq_of_not_mentions (fun x hx => evalInstr_preserves_other heval hx) hnm]
    exact hkey
  · rw [evalInstr_preserves_other heval hne]
    exact hr

/-- Pure lookup CSE pass over a basic block. -/
def csePass (tbl : CseTable) : List Instr → List Instr
  | [] => []
  | i :: rest =>
    match i with
    | .mapGet d m k =>
      let key := CseKey.kMapGet m k
      match cseLookup tbl key with
      | some r => Instr.copy d r :: csePass (cseRecord key d tbl) rest
      | none => i :: csePass (cseRecord key d tbl) rest
    | .mapContains d m k =>
      let key := CseKey.kMapContains m k
      match cseLookup tbl key with
      | some r => Instr.copy d r :: csePass (cseRecord key d tbl) rest
      | none => i :: csePass (cseRecord key d tbl) rest
    | .arrGet d a idx =>
      let key := CseKey.kArrGet a idx
      match cseLookup tbl key with
      | some r => Instr.copy d r :: csePass (cseRecord key d tbl) rest
      | none => i :: csePass (cseRecord key d tbl) rest
    | .arrLen d a =>
      let key := CseKey.kArrLen a
      match cseLookup tbl key with
      | some r => Instr.copy d r :: csePass (cseRecord key d tbl) rest
      | none => i :: csePass (cseRecord key d tbl) rest
    | _ => i :: csePass (cseKill i.dst tbl) rest

/-- Helper: recording a freshly evaluated lookup key preserves `CseInv`. -/
theorem cseInv_record_preserved {env env' : Env} {i : Instr} {key : CseKey} {v : ValObj}
    {tbl : CseTable}
    (hinv : CseInv env tbl)
    (heval : evalInstr env i = some env')
    (hkeyOld : evalCseKey env key = some v)
    (hdstNew : env' i.dst = some v) :
    CseInv env' (cseRecord key i.dst tbl) := by
  unfold cseRecord
  split
  · exact cseInv_kill_preserved hinv heval
  · rename_i hnm
    have hnm' : key.mentions i.dst = false := by
      cases h : key.mentions i.dst
      · rfl
      · exact absurd h hnm
    intro k' r' hmem
    cases hmem with
    | head =>
      refine ⟨v, ?_, hdstNew⟩
      rw [evalCseKey_eq_of_not_mentions (fun x hx => evalInstr_preserves_other heval hx) hnm']
      exact hkeyOld
    | tail _ hmemKill =>
      exact cseInv_kill_preserved hinv heval k' r' hmemKill

/-- Main Theorem (Part 3): Pure immutable map/array lookup CSE is 100% semantics-preserving. -/
theorem csePass_sound (code : List Instr) (env : Env) (tbl : CseTable)
    (hinv : CseInv env tbl) :
    evalBlock env (csePass tbl code) = evalBlock env code := by
  induction code generalizing env tbl with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | mapGet d m k =>
      simp only [csePass]
      cases hlk : cseLookup tbl (.kMapGet m k) with
      | some r =>
        have hmem := cseLookup_mem hlk
        rcases hinv (.kMapGet m k) r hmem with ⟨v, hkey, hr⟩
        simp only [evalCseKey] at hkey
        cases hm : env m with
        | none => simp [hm] at hkey
        | some vm =>
          cases vm with
          | vMap mp =>
            cases hk : env k with
            | none => simp [hm, hk] at hkey
            | some vk =>
              cases vk with
              | vInt kv =>
                simp [hm, hk] at hkey
                subst hkey
                simp only [evalBlock, evalInstr, hm, hk, hr]
                apply ih
                exact cseInv_record_preserved hinv (i := .mapGet d m k) (v := .vLookup (mapGet mp kv))
                  (by simp [evalInstr, hm, hk]) (by simp [evalCseKey, hm, hk])
                  (by simp [Instr.dst, envSet_eq])
              | _ => simp [hm, hk] at hkey
          | _ => simp [hm] at hkey
      | none =>
        simp only [evalBlock]
        cases hev : evalInstr env (.mapGet d m k) with
        | none => rfl
        | some env' =>
          have hkeyVal : ∃ v, evalCseKey env (.kMapGet m k) = some v ∧ env' d = some v := by
            simp only [evalInstr] at hev
            cases hm : env m with
            | none => simp [hm] at hev
            | some vm =>
              cases vm with
              | vMap mp =>
                cases hk : env k with
                | none => simp [hm, hk] at hev
                | some vk =>
                  cases vk with
                  | vInt kv =>
                    simp [hm, hk] at hev; subst hev
                    exact ⟨.vLookup (mapGet mp kv), by simp [evalCseKey, hm, hk], envSet_eq _ _ _⟩
                  | _ => simp [hm, hk] at hev
              | _ => simp [hm] at hev
          rcases hkeyVal with ⟨v, hkeyOld, hdstNew⟩
          exact ih env' (cseRecord (.kMapGet m k) d tbl)
            (cseInv_record_preserved hinv hev hkeyOld hdstNew)
    | mapContains d m k =>
      simp only [csePass]
      cases hlk : cseLookup tbl (.kMapContains m k) with
      | some r =>
        have hmem := cseLookup_mem hlk
        rcases hinv (.kMapContains m k) r hmem with ⟨v, hkey, hr⟩
        simp only [evalCseKey] at hkey
        cases hm : env m with
        | none => simp [hm] at hkey
        | some vm =>
          cases vm with
          | vMap mp =>
            cases hk : env k with
            | none => simp [hm, hk] at hkey
            | some vk =>
              cases vk with
              | vInt kv =>
                simp [hm, hk] at hkey
                subst hkey
                simp only [evalBlock, evalInstr, hm, hk, hr]
                apply ih
                exact cseInv_record_preserved hinv (i := .mapContains d m k) (v := .vBool (mapContains mp kv))
                  (by simp [evalInstr, hm, hk]) (by simp [evalCseKey, hm, hk])
                  (by simp [Instr.dst, envSet_eq])
              | _ => simp [hm, hk] at hkey
          | _ => simp [hm] at hkey
      | none =>
        simp only [evalBlock]
        cases hev : evalInstr env (.mapContains d m k) with
        | none => rfl
        | some env' =>
          have hkeyVal : ∃ v, evalCseKey env (.kMapContains m k) = some v ∧ env' d = some v := by
            simp only [evalInstr] at hev
            cases hm : env m with
            | none => simp [hm] at hev
            | some vm =>
              cases vm with
              | vMap mp =>
                cases hk : env k with
                | none => simp [hm, hk] at hev
                | some vk =>
                  cases vk with
                  | vInt kv =>
                    simp [hm, hk] at hev; subst hev
                    exact ⟨.vBool (mapContains mp kv), by simp [evalCseKey, hm, hk], envSet_eq _ _ _⟩
                  | _ => simp [hm, hk] at hev
              | _ => simp [hm] at hev
          rcases hkeyVal with ⟨v, hkeyOld, hdstNew⟩
          exact ih env' (cseRecord (.kMapContains m k) d tbl)
            (cseInv_record_preserved hinv hev hkeyOld hdstNew)
    | arrGet d a idx =>
      simp only [csePass]
      cases hlk : cseLookup tbl (.kArrGet a idx) with
      | some r =>
        have hmem := cseLookup_mem hlk
        rcases hinv (.kArrGet a idx) r hmem with ⟨v, hkey, hr⟩
        simp only [evalCseKey] at hkey
        cases ha : env a with
        | none => simp [ha] at hkey
        | some va =>
          cases va with
          | vArr arr =>
            cases hi : env idx with
            | none => simp [ha, hi] at hkey
            | some vi =>
              cases vi with
              | vInt iv =>
                simp [ha, hi] at hkey
                subst hkey
                simp only [evalBlock, evalInstr, ha, hi, hr]
                apply ih
                exact cseInv_record_preserved hinv (i := .arrGet d a idx) (v := .vArrRes (arrGet arr iv))
                  (by simp [evalInstr, ha, hi]) (by simp [evalCseKey, ha, hi])
                  (by simp [Instr.dst, envSet_eq])
              | _ => simp [ha, hi] at hkey
          | _ => simp [ha] at hkey
      | none =>
        simp only [evalBlock]
        cases hev : evalInstr env (.arrGet d a idx) with
        | none => rfl
        | some env' =>
          have hkeyVal : ∃ v, evalCseKey env (.kArrGet a idx) = some v ∧ env' d = some v := by
            simp only [evalInstr] at hev
            cases ha : env a with
            | none => simp [ha] at hev
            | some va =>
              cases va with
              | vArr arr =>
                cases hi : env idx with
                | none => simp [ha, hi] at hev
                | some vi =>
                  cases vi with
                  | vInt iv =>
                    simp [ha, hi] at hev; subst hev
                    exact ⟨.vArrRes (arrGet arr iv), by simp [evalCseKey, ha, hi], envSet_eq _ _ _⟩
                  | _ => simp [ha, hi] at hev
              | _ => simp [ha] at hev
          rcases hkeyVal with ⟨v, hkeyOld, hdstNew⟩
          exact ih env' (cseRecord (.kArrGet a idx) d tbl)
            (cseInv_record_preserved hinv hev hkeyOld hdstNew)
    | arrLen d a =>
      simp only [csePass]
      cases hlk : cseLookup tbl (.kArrLen a) with
      | some r =>
        have hmem := cseLookup_mem hlk
        rcases hinv (.kArrLen a) r hmem with ⟨v, hkey, hr⟩
        simp only [evalCseKey] at hkey
        cases ha : env a with
        | none => simp [ha] at hkey
        | some va =>
          cases va with
          | vArr arr =>
            simp [ha] at hkey
            subst hkey
            simp only [evalBlock, evalInstr, ha, hr]
            apply ih
            exact cseInv_record_preserved hinv (i := .arrLen d a) (v := .vInt (arrLen arr))
              (by simp [evalInstr, ha]) (by simp [evalCseKey, ha])
              (by simp [Instr.dst, envSet_eq])
          | _ => simp [ha] at hkey
      | none =>
        simp only [evalBlock]
        cases hev : evalInstr env (.arrLen d a) with
        | none => rfl
        | some env' =>
          have hkeyVal : ∃ v, evalCseKey env (.kArrLen a) = some v ∧ env' d = some v := by
            simp only [evalInstr] at hev
            cases ha : env a with
            | none => simp [ha] at hev
            | some va =>
              cases va with
              | vArr arr =>
                simp [ha] at hev; subst hev
                exact ⟨.vInt (arrLen arr), by simp [evalCseKey, ha], envSet_eq _ _ _⟩
              | _ => simp [ha] at hev
          rcases hkeyVal with ⟨v, hkeyOld, hdstNew⟩
          exact ih env' (cseRecord (.kArrLen a) d tbl)
            (cseInv_record_preserved hinv hev hkeyOld hdstNew)
    | constInt d n =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.constInt d n) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | constBool d b =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.constBool d b) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | constLookupNotFound d =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.constLookupNotFound d) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | copy d s =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.copy d s) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | wrapFound d s =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.wrapFound d s) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | wrapArrOk d s =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.wrapArrOk d s) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | add d x y =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.add d x y) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | mapEmpty d =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.mapEmpty d) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | mapSet d m k v =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.mapSet d m k v) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | mapRemove d m k =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.mapRemove d m k) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | arrMake d len initVal =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.arrMake d len initVal) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)
    | arrSet d a idx v =>
      simp only [csePass, evalBlock]
      cases hev : evalInstr env (.arrSet d a idx v) with
      | none => rfl
      | some env' => exact ih env' (cseKill d tbl) (cseInv_kill_preserved hinv hev)

/-- Corollary: Running `csePass` from an empty table preserves exact block semantics. -/
theorem csePass_empty_sound (code : List Instr) (env : Env) :
    evalBlock env (csePass [] code) = evalBlock env code :=
  csePass_sound code env [] (cseInv_nil env)

/-! ============================================================================
    Part 4: Immutable Map & Array Load-Forwarding (STLF) & Pass Composition
    ============================================================================ -/

/-- Facts tracked by the pure immutable load-forwarding pass. -/
inductive FwdFact where
  /-- `d` holds `mapSet m k v` (so `mapGet d k = .found v`, `mapContains d k = true`). -/
  | fMapSet (d m k v : VReg)
  /-- `d` holds `mapRemove m k` (so `mapGet d k = .notFound`, `mapContains d k = false`). -/
  | fMapRemove (d m k : VReg)
  /-- `d` holds a succeeded `arrSet a idx v` (so `arrGet d idx = .ok v`). -/
  | fArrSet (d a idx v : VReg)
  deriving DecidableEq, Repr

/-- Whether a `FwdFact` mentions register `r`. -/
def FwdFact.mentions (r : VReg) : FwdFact → Bool
  | .fMapSet d m k v => d == r || m == r || k == r || v == r
  | .fMapRemove d m k => d == r || m == r || k == r
  | .fArrSet d a idx v => d == r || a == r || idx == r || v == r

/-- Semantic validity of a single `FwdFact` in `env`. -/
def FwdFact.valid (env : Env) : FwdFact → Prop
  | .fMapSet d m k v =>
    ∃ mp kv vv,
      env m = some (.vMap mp) ∧
      env k = some (.vInt kv) ∧
      env v = some (.vInt vv) ∧
      env d = some (.vMap (mapSet mp kv vv))
  | .fMapRemove d m k =>
    ∃ mp kv,
      env m = some (.vMap mp) ∧
      env k = some (.vInt kv) ∧
      env d = some (.vMap (mapRemove mp kv))
  | .fArrSet d a idx v =>
    ∃ arr arr' iv vv,
      env a = some (.vArr arr) ∧
      env idx = some (.vInt iv) ∧
      env v = some (.vInt vv) ∧
      arrSet arr iv vv = some arr' ∧
      env d = some (.vArr arr')

abbrev FwdTable := List FwdFact

def FwdInv (env : Env) (ft : FwdTable) : Prop :=
  ∀ f, f ∈ ft → f.valid env

theorem fwdInv_nil (env : Env) : FwdInv env [] := by
  intro f h; cases h

def fwdKill (r : VReg) (ft : FwdTable) : FwdTable :=
  ft.filter (fun f => !(f.mentions r))

def fwdAdd (f : FwdFact) (d : VReg) (ft : FwdTable) : FwdTable :=
  let killed := fwdKill d ft
  match f with
  | .fMapSet d' m k v =>
    if d' == d && m != d && k != d && v != d then f :: killed else killed
  | .fMapRemove d' m k =>
    if d' == d && m != d && k != d then f :: killed else killed
  | .fArrSet d' a idx v =>
    if d' == d && a != d && idx != d && v != d then f :: killed else killed

/-- Query forwarding table for a `mapGet m k` result. -/
inductive MapGetFwd where
  | fwdFound (v : VReg)
  | fwdNotFound
  | noFwd
  deriving DecidableEq, Repr

def fwdLookupMapGet : FwdTable → VReg → VReg → MapGetFwd
  | [], _, _ => .noFwd
  | .fMapSet d _ k v :: rest, m, k' =>
    if d == m && k == k' then .fwdFound v else fwdLookupMapGet rest m k'
  | .fMapRemove d _ k :: rest, m, k' =>
    if d == m && k == k' then .fwdNotFound else fwdLookupMapGet rest m k'
  | .fArrSet _ _ _ _ :: rest, m, k' => fwdLookupMapGet rest m k'

/-- Query forwarding table for a `mapContains m k` result. -/
def fwdLookupMapContains : FwdTable → VReg → VReg → Option Bool
  | [], _, _ => none
  | .fMapSet d _ k _ :: rest, m, k' =>
    if d == m && k == k' then some true else fwdLookupMapContains rest m k'
  | .fMapRemove d _ k :: rest, m, k' =>
    if d == m && k == k' then some false else fwdLookupMapContains rest m k'
  | .fArrSet _ _ _ _ :: rest, m, k' => fwdLookupMapContains rest m k'

/-- Query forwarding table for an `arrGet a idx` result. -/
def fwdLookupArrGet : FwdTable → VReg → VReg → Option VReg
  | [], _, _ => none
  | .fArrSet d _ idx v :: rest, a, idx' =>
    if d == a && idx == idx' then some v else fwdLookupArrGet rest a idx'
  | _ :: rest, a, idx' => fwdLookupArrGet rest a idx'

theorem fwdFact_valid_preserved {env env' : Env} {i : Instr} {f : FwdFact}
    (hval : f.valid env) (heval : evalInstr env i = some env')
    (hnm : f.mentions i.dst = false) :
    f.valid env' := by
  cases f with
  | fMapSet d m k v =>
    simp [FwdFact.mentions] at hnm
    rcases hnm with ⟨⟨⟨hd, hm⟩, hk⟩, hv⟩
    rcases hval with ⟨mp, kv, vv, hem, hek, hev, hed⟩
    refine ⟨mp, kv, vv, ?_, ?_, ?_, ?_⟩
    · rw [evalInstr_preserves_other heval hm]; exact hem
    · rw [evalInstr_preserves_other heval hk]; exact hek
    · rw [evalInstr_preserves_other heval hv]; exact hev
    · rw [evalInstr_preserves_other heval hd]; exact hed
  | fMapRemove d m k =>
    simp [FwdFact.mentions] at hnm
    rcases hnm with ⟨⟨hd, hm⟩, hk⟩
    rcases hval with ⟨mp, kv, hem, hek, hed⟩
    refine ⟨mp, kv, ?_, ?_, ?_⟩
    · rw [evalInstr_preserves_other heval hm]; exact hem
    · rw [evalInstr_preserves_other heval hk]; exact hek
    · rw [evalInstr_preserves_other heval hd]; exact hed
  | fArrSet d a idx v =>
    simp [FwdFact.mentions] at hnm
    rcases hnm with ⟨⟨⟨hd, ha⟩, hi⟩, hv⟩
    rcases hval with ⟨arr, arr', iv, vv, hea, hei, hev, hset, hed⟩
    refine ⟨arr, arr', iv, vv, ?_, ?_, ?_, hset, ?_⟩
    · rw [evalInstr_preserves_other heval ha]; exact hea
    · rw [evalInstr_preserves_other heval hi]; exact hei
    · rw [evalInstr_preserves_other heval hv]; exact hev
    · rw [evalInstr_preserves_other heval hd]; exact hed

theorem fwdInv_kill_preserved {env env' : Env} {i : Instr} {ft : FwdTable}
    (hinv : FwdInv env ft) (heval : evalInstr env i = some env') :
    FwdInv env' (fwdKill i.dst ft) := by
  intro f hmem
  rw [fwdKill, List.mem_filter] at hmem
  rcases hmem with ⟨hmemFt, hpred⟩
  simp at hpred
  exact fwdFact_valid_preserved (hinv f hmemFt) heval hpred

theorem fwdLookupMapGet_sound {env : Env} {ft : FwdTable} {m k : VReg}
    (hinv : FwdInv env ft) :
    match fwdLookupMapGet ft m k with
    | .fwdFound v =>
      ∃ mp kv vv, env m = some (.vMap mp) ∧ env k = some (.vInt kv) ∧
        env v = some (.vInt vv) ∧ mapGet mp kv = .found vv
    | .fwdNotFound =>
      ∃ mp kv, env m = some (.vMap mp) ∧ env k = some (.vInt kv) ∧
        mapGet mp kv = .notFound
    | .noFwd => True := by
  induction ft with
  | nil => trivial
  | cons f rest ih =>
    have hinvRest : FwdInv env rest := fun f' hm => hinv f' (List.Mem.tail f hm)
    cases f with
    | fMapSet d m0 k0 v0 =>
      simp only [fwdLookupMapGet]
      by_cases hcond : (d == m && k0 == k) = true
      · simp only [hcond, ↓reduceIte]
        simp at hcond
        rcases hcond with ⟨hd, hk⟩
        subst hd; subst hk
        rcases hinv (.fMapSet d m0 k0 v0) (List.Mem.head rest) with ⟨mp, kv, vv, _, hek, hev, hed⟩
        exact ⟨mapSet mp kv vv, kv, vv, hed, hek, hev, mapGet_set_eq mp kv vv⟩
      · simp only [hcond]
        exact ih hinvRest
    | fMapRemove d m0 k0 =>
      simp only [fwdLookupMapGet]
      by_cases hcond : (d == m && k0 == k) = true
      · simp only [hcond, ↓reduceIte]
        simp at hcond
        rcases hcond with ⟨hd, hk⟩
        subst hd; subst hk
        rcases hinv (.fMapRemove d m0 k0) (List.Mem.head rest) with ⟨mp, kv, _, hek, hed⟩
        exact ⟨mapRemove mp kv, kv, hed, hek, mapGet_remove_eq mp kv⟩
      · simp only [hcond]
        exact ih hinvRest
    | fArrSet _ _ _ _ =>
      exact ih hinvRest

theorem fwdLookupMapContains_sound {env : Env} {ft : FwdTable} {m k : VReg} {b : Bool}
    (hinv : FwdInv env ft) (hlk : fwdLookupMapContains ft m k = some b) :
    ∃ mp kv, env m = some (.vMap mp) ∧ env k = some (.vInt kv) ∧ mapContains mp kv = b := by
  induction ft with
  | nil => simp [fwdLookupMapContains] at hlk
  | cons f rest ih =>
    have hinvRest : FwdInv env rest := fun f' hm => hinv f' (List.Mem.tail f hm)
    cases f with
    | fMapSet d m0 k0 v0 =>
      simp only [fwdLookupMapContains] at hlk
      split at hlk
      · rename_i hcond
        simp at hcond
        rcases hcond with ⟨hd, hk⟩
        injection hlk with hb
        subst hd; subst hk; subst hb
        rcases hinv (.fMapSet d m0 k0 v0) (List.Mem.head rest) with ⟨mp, kv, vv, _, hek, _, hed⟩
        exact ⟨mapSet mp kv vv, kv, hed, hek, mapContains_set_eq mp kv vv⟩
      · exact ih hinvRest hlk
    | fMapRemove d m0 k0 =>
      simp only [fwdLookupMapContains] at hlk
      split at hlk
      · rename_i hcond
        simp at hcond
        rcases hcond with ⟨hd, hk⟩
        injection hlk with hb
        subst hd; subst hk; subst hb
        rcases hinv (.fMapRemove d m0 k0) (List.Mem.head rest) with ⟨mp, kv, _, hek, hed⟩
        exact ⟨mapRemove mp kv, kv, hed, hek, mapContains_remove_eq mp kv⟩
      · exact ih hinvRest hlk
    | fArrSet _ _ _ _ =>
      exact ih hinvRest hlk

theorem fwdLookupArrGet_sound {env : Env} {ft : FwdTable} {a idx v : VReg}
    (hinv : FwdInv env ft) (hlk : fwdLookupArrGet ft a idx = some v) :
    ∃ arr iv vv, env a = some (.vArr arr) ∧ env idx = some (.vInt iv) ∧
      env v = some (.vInt vv) ∧ arrGet arr iv = .ok vv := by
  induction ft with
  | nil => simp [fwdLookupArrGet] at hlk
  | cons f rest ih =>
    have hinvRest : FwdInv env rest := fun f' hm => hinv f' (List.Mem.tail f hm)
    cases f with
    | fArrSet d a0 idx0 v0 =>
      simp only [fwdLookupArrGet] at hlk
      split at hlk
      · rename_i hcond
        simp at hcond
        rcases hcond with ⟨hd, hi⟩
        injection hlk with hv
        subst hd; subst hi; subst hv
        rcases hinv (.fArrSet d a0 idx0 v0) (List.Mem.head rest) with
          ⟨arr, arr', iv, vv, _, hei, hev, hset, hed⟩
        exact ⟨arr', iv, vv, hed, hei, hev, arrGet_set_eq hset⟩
      · exact ih hinvRest hlk
    | fMapSet _ _ _ _ => exact ih hinvRest hlk
    | fMapRemove _ _ _ => exact ih hinvRest hlk

/-- Pure immutable store-to-load forwarding pass over a basic block. -/
def fwdPass (ft : FwdTable) : List Instr → List Instr
  | [] => []
  | i :: rest =>
    match i with
    | .mapSet d m k v =>
      i :: fwdPass (fwdAdd (.fMapSet d m k v) d ft) rest
    | .mapRemove d m k =>
      i :: fwdPass (fwdAdd (.fMapRemove d m k) d ft) rest
    | .arrSet d a idx v =>
      i :: fwdPass (fwdAdd (.fArrSet d a idx v) d ft) rest
    | .mapGet d m k =>
      match fwdLookupMapGet ft m k with
      | .fwdFound v => Instr.wrapFound d v :: fwdPass (fwdKill d ft) rest
      | .fwdNotFound => Instr.constLookupNotFound d :: fwdPass (fwdKill d ft) rest
      | .noFwd => i :: fwdPass (fwdKill d ft) rest
    | .mapContains d m k =>
      match fwdLookupMapContains ft m k with
      | some b => Instr.constBool d b :: fwdPass (fwdKill d ft) rest
      | none => i :: fwdPass (fwdKill d ft) rest
    | .arrGet d a idx =>
      match fwdLookupArrGet ft a idx with
      | some v => Instr.wrapArrOk d v :: fwdPass (fwdKill d ft) rest
      | none => i :: fwdPass (fwdKill d ft) rest
    | _ => i :: fwdPass (fwdKill i.dst ft) rest

/-- Main Theorem (Part 4): Pure immutable map/array load-forwarding is 100% semantics-preserving. -/
theorem fwdPass_sound (code : List Instr) (env : Env) (ft : FwdTable)
    (hinv : FwdInv env ft) :
    evalBlock env (fwdPass ft code) = evalBlock env code := by
  induction code generalizing env ft with
  | nil => rfl
  | cons i rest ih =>
    cases i with
    | mapSet d m k v =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.mapSet d m k v) with
      | none => rfl
      | some env' =>
        apply ih
        simp only [fwdAdd]
        split
        · rename_i hcond
          simp at hcond
          rcases hcond with ⟨⟨hm, hk⟩, hv⟩
          intro f hmem
          cases hmem with
          | head =>
            simp only [evalInstr] at hev
            cases hem : env m with
            | none => simp [hem] at hev
            | some vm =>
              cases vm with
              | vMap mp =>
                cases hek : env k with
                | none => simp [hem, hek] at hev
                | some vk =>
                  cases vk with
                  | vInt kv =>
                    cases hevv : env v with
                    | none => simp [hem, hek, hevv] at hev
                    | some vv =>
                      cases vv with
                      | vInt val =>
                        simp [hem, hek, hevv] at hev; subst hev
                        refine ⟨mp, kv, val, ?_, ?_, ?_, envSet_eq _ _ _⟩
                        · rw [envSet_ne _ _ _ _ hm]; exact hem
                        · rw [envSet_ne _ _ _ _ hk]; exact hek
                        · rw [envSet_ne _ _ _ _ hv]; exact hevv
                      | _ => simp [hem, hek, hevv] at hev
                  | _ => simp [hem, hek] at hev
              | _ => simp [hem] at hev
          | tail _ hkill => exact fwdInv_kill_preserved hinv hev f hkill
        · exact fwdInv_kill_preserved hinv hev
    | mapRemove d m k =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.mapRemove d m k) with
      | none => rfl
      | some env' =>
        apply ih
        simp only [fwdAdd]
        split
        · rename_i hcond
          simp at hcond
          rcases hcond with ⟨hm, hk⟩
          intro f hmem
          cases hmem with
          | head =>
            simp only [evalInstr] at hev
            cases hem : env m with
            | none => simp [hem] at hev
            | some vm =>
              cases vm with
              | vMap mp =>
                cases hek : env k with
                | none => simp [hem, hek] at hev
                | some vk =>
                  cases vk with
                  | vInt kv =>
                    simp [hem, hek] at hev; subst hev
                    refine ⟨mp, kv, ?_, ?_, envSet_eq _ _ _⟩
                    · rw [envSet_ne _ _ _ _ hm]; exact hem
                    · rw [envSet_ne _ _ _ _ hk]; exact hek
                  | _ => simp [hem, hek] at hev
              | _ => simp [hem] at hev
          | tail _ hkill => exact fwdInv_kill_preserved hinv hev f hkill
        · exact fwdInv_kill_preserved hinv hev
    | arrSet d a idx v =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.arrSet d a idx v) with
      | none => rfl
      | some env' =>
        apply ih
        simp only [fwdAdd]
        split
        · rename_i hcond
          simp at hcond
          rcases hcond with ⟨⟨ha, hi⟩, hv⟩
          intro f hmem
          cases hmem with
          | head =>
            simp only [evalInstr] at hev
            cases hea : env a with
            | none => simp [hea] at hev
            | some va =>
              cases va with
              | vArr arr =>
                cases hei : env idx with
                | none => simp [hea, hei] at hev
                | some vi =>
                  cases vi with
                  | vInt iv =>
                    cases hevv : env v with
                    | none => simp [hea, hei, hevv] at hev
                    | some vv =>
                      cases vv with
                      | vInt val =>
                        simp [hea, hei, hevv] at hev
                        cases hset : arrSet arr iv val with
                        | none => simp [hset] at hev
                        | some arr' =>
                          simp [hset] at hev; subst hev
                          refine ⟨arr, arr', iv, val, ?_, ?_, ?_, hset, envSet_eq _ _ _⟩
                          · rw [envSet_ne _ _ _ _ ha]; exact hea
                          · rw [envSet_ne _ _ _ _ hi]; exact hei
                          · rw [envSet_ne _ _ _ _ hv]; exact hevv
                      | _ => simp [hea, hei, hevv] at hev
                  | _ => simp [hea, hei] at hev
              | _ => simp [hea] at hev
          | tail _ hkill => exact fwdInv_kill_preserved hinv hev f hkill
        · exact fwdInv_kill_preserved hinv hev
    | mapGet d m k =>
      simp only [fwdPass]
      have hspec := fwdLookupMapGet_sound (m := m) (k := k) hinv
      cases hlk : fwdLookupMapGet ft m k with
      | fwdFound v =>
        rw [hlk] at hspec
        rcases hspec with ⟨mp, kv, vv, hm, hk, hv, hget⟩
        simp only [evalBlock, evalInstr, hm, hk, hv, hget]
        exact ih _ (fwdKill d ft)
          (fwdInv_kill_preserved hinv (i := .mapGet d m k) (by simp [evalInstr, hm, hk, hget]))
      | fwdNotFound =>
        rw [hlk] at hspec
        rcases hspec with ⟨mp, kv, hm, hk, hget⟩
        simp only [evalBlock, evalInstr, hm, hk, hget]
        exact ih _ (fwdKill d ft)
          (fwdInv_kill_preserved hinv (i := .mapGet d m k) (by simp [evalInstr, hm, hk, hget]))
      | noFwd =>
        simp only [evalBlock]
        cases hev : evalInstr env (.mapGet d m k) with
        | none => rfl
        | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | mapContains d m k =>
      simp only [fwdPass]
      cases hlk : fwdLookupMapContains ft m k with
      | some b =>
        rcases fwdLookupMapContains_sound hinv hlk with ⟨mp, kv, hm, hk, hc⟩
        simp only [evalBlock, evalInstr, hm, hk, hc]
        exact ih _ (fwdKill d ft)
          (fwdInv_kill_preserved hinv (i := .mapContains d m k) (by simp [evalInstr, hm, hk, hc]))
      | none =>
        simp only [evalBlock]
        cases hev : evalInstr env (.mapContains d m k) with
        | none => rfl
        | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | arrGet d a idx =>
      simp only [fwdPass]
      cases hlk : fwdLookupArrGet ft a idx with
      | some v =>
        rcases fwdLookupArrGet_sound hinv hlk with ⟨arr, iv, vv, ha, hi, hv, hg⟩
        simp only [evalBlock, evalInstr, ha, hi, hv, hg]
        exact ih _ (fwdKill d ft)
          (fwdInv_kill_preserved hinv (i := .arrGet d a idx) (by simp [evalInstr, ha, hi, hg]))
      | none =>
        simp only [evalBlock]
        cases hev : evalInstr env (.arrGet d a idx) with
        | none => rfl
        | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | constInt d n =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.constInt d n) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | constBool d b =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.constBool d b) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | constLookupNotFound d =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.constLookupNotFound d) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | copy d s =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.copy d s) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | wrapFound d s =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.wrapFound d s) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | wrapArrOk d s =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.wrapArrOk d s) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | add d x y =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.add d x y) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | mapEmpty d =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.mapEmpty d) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | arrMake d len initVal =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.arrMake d len initVal) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)
    | arrLen d a =>
      simp only [fwdPass, evalBlock]
      cases hev : evalInstr env (.arrLen d a) with
      | none => rfl
      | some env' => exact ih env' (fwdKill d ft) (fwdInv_kill_preserved hinv hev)

/-- Corollary: Running `fwdPass` from an empty table preserves exact block semantics. -/
theorem fwdPass_empty_sound (code : List Instr) (env : Env) :
    evalBlock env (fwdPass [] code) = evalBlock env code :=
  fwdPass_sound code env [] (fwdInv_nil env)

/-- Composed Optimization Pipeline: Load-Forwarding followed by Pure Lookup CSE. -/
def optLookupPipeline (code : List Instr) : List Instr :=
  csePass [] (fwdPass [] code)

/-- Main Composition Theorem: `csePass ∘ fwdPass` is 100% semantics-preserving. -/
theorem optLookupPipeline_sound (code : List Instr) (env : Env) :
    evalBlock env (optLookupPipeline code) = evalBlock env code := by
  unfold optLookupPipeline
  rw [csePass_empty_sound, fwdPass_empty_sound]

/-! ============================================================================
    Part 5: Dense Bounded Integer-Keyed Direct-Index Map Specialization Soundness
    ============================================================================ -/

/-- Static integer range predicate `k ∈ [lo, lo + cap)`. -/
def InRange (lo : Int) (cap : Nat) (k : Int) : Prop :=
  lo ≤ k ∧ k < lo + Int.ofNat cap

/-- Decidable range check mirroring the runtime/static guard `lo <= k && k < lo + cap`. -/
def inRangeBool (lo : Int) (cap : Nat) (k : Int) : Bool :=
  decide (lo ≤ k) && decide (k < lo + Int.ofNat cap)

theorem inRangeBool_eq_true_iff (lo : Int) (cap : Nat) (k : Int) :
    inRangeBool lo cap k = true ↔ InRange lo cap k := by
  simp [inRangeBool, InRange]

theorem inRange_offset_lt {lo : Int} {cap : Nat} {k : Int} (h : InRange lo cap k) :
    (k - lo).toNat < cap := by
  rcases h with ⟨hlo, hhi⟩
  rw [Int.ofNat_eq_natCast] at hhi
  omega

theorem inRange_offset_inj {lo : Int} {cap : Nat} {k1 k2 : Int}
    (h1 : InRange lo cap k1) (h2 : InRange lo cap k2)
    (hne : k1 ≠ k2) : (k1 - lo).toNat ≠ (k2 - lo).toNat := by
  rcases h1 with ⟨hlo1, _⟩
  rcases h2 with ⟨hlo2, _⟩
  omega

/-- Dense direct-indexed representation of a key-optional map `Map(Int, Int)` over `[lo, lo + cap)`.
    Maintains a flat value array `vals` and a presence bitmap `present` of length `cap`. -/
structure DenseMap where
  lo : Int
  cap : Nat
  vals : List Int
  present : List Bool
  deriving DecidableEq, Repr

/-- Create an empty dense direct-indexed map for `[lo, lo + cap)`. -/
def denseEmpty (lo : Int) (cap : Nat) : DenseMap :=
  { lo := lo
    cap := cap
    vals := List.replicate cap 0
    present := List.replicate cap false }

/-- O(1) direct-indexed lookup on `DenseMap`. -/
def denseGet (dm : DenseMap) (k : Int) : LookupRes :=
  if inRangeBool dm.lo dm.cap k then
    let idx := (k - dm.lo).toNat
    if listGetD dm.present idx false then
      .found (listGetD dm.vals idx 0)
    else
      .notFound
  else
    .notFound

/-- O(1) direct-indexed membership query on `DenseMap`. -/
def denseContains (dm : DenseMap) (k : Int) : Bool :=
  if inRangeBool dm.lo dm.cap k then
    listGetD dm.present (k - dm.lo).toNat false
  else
    false

/-- O(1) direct-indexed update on `DenseMap` (no-op if out of range). -/
def denseSet (dm : DenseMap) (k v : Int) : DenseMap :=
  if inRangeBool dm.lo dm.cap k then
    let idx := (k - dm.lo).toNat
    { dm with
      vals := listSet dm.vals idx v
      present := listSet dm.present idx true }
  else
    dm

/-- O(1) direct-indexed removal on `DenseMap` (no-op if out of range). -/
def denseRemove (dm : DenseMap) (k : Int) : DenseMap :=
  if inRangeBool dm.lo dm.cap k then
    let idx := (k - dm.lo).toNat
    { dm with present := listSet dm.present idx false }
  else
    dm

/-- Refinement relation between a dense direct-indexed map `dm` and a sparse `ImmMap` `m`. -/
structure DenseMapRefines (dm : DenseMap) (m : ImmMap) : Prop where
  vals_len : dm.vals.length = dm.cap
  present_len : dm.present.length = dm.cap
  keys_in_range : mapKeysSat (InRange dm.lo dm.cap) m
  lookup_agree : ∀ k, InRange dm.lo dm.cap k →
    let idx := (k - dm.lo).toNat
    if listGetD dm.present idx false then
      mapGet m k = .found (listGetD dm.vals idx 0)
    else
      mapGet m k = .notFound

theorem denseEmpty_refines (lo : Int) (cap : Nat) :
    DenseMapRefines (denseEmpty lo cap) mapEmpty where
  vals_len := List.length_replicate
  present_len := List.length_replicate
  keys_in_range := mapKeysSat_empty (InRange lo cap)
  lookup_agree := by
    intro k hk
    have hlt := inRange_offset_lt hk
    simp [denseEmpty, listGetD_replicate cap false false (k - lo).toNat hlt, mapGet_empty]

/-- Main Lookup Equivalence: `denseGet dm k = mapGet m k` for ALL integer keys `k`
    (both in-range and out-of-range!). -/
theorem denseGet_sound {dm : DenseMap} {m : ImmMap} (href : DenseMapRefines dm m) (k : Int) :
    denseGet dm k = mapGet m k := by
  unfold denseGet
  by_cases hr : InRange dm.lo dm.cap k
  · have hrb : inRangeBool dm.lo dm.cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hr
    simp only [hrb, ↓reduceIte]
    have hag := href.lookup_agree k hr
    dsimp only at hag
    split at hag <;> rename_i hp
    · simp [hp, hag]
    · simp [hp, hag]
  · have hrb : inRangeBool dm.lo dm.cap k = false := by
      cases h : inRangeBool dm.lo dm.cap k
      · rfl
      · exact absurd ((inRangeBool_eq_true_iff _ _ _).mp h) hr
    simp only [hrb, Bool.false_eq_true, ↓reduceIte]
    cases hget : mapGet m k with
    | notFound => rfl
    | found v => exact absurd (href.keys_in_range k v hget) hr

/-- Membership Equivalence: `denseContains dm k = mapContains m k` for ALL integer keys `k`. -/
theorem denseContains_sound {dm : DenseMap} {m : ImmMap} (href : DenseMapRefines dm m) (k : Int) :
    denseContains dm k = mapContains m k := by
  have hg := denseGet_sound href k
  unfold mapContains
  rw [← hg]
  unfold denseContains denseGet
  by_cases hrb : inRangeBool dm.lo dm.cap k = true
  · simp only [hrb, ↓reduceIte]
    cases listGetD dm.present (k - dm.lo).toNat false <;> rfl
  · simp [hrb]

/-- Update Refinement: `denseSet dm k v` refines `mapSet m k v` whenever `k ∈ [lo, lo + cap)`. -/
theorem denseSet_refines {dm : DenseMap} {m : ImmMap} {k v : Int}
    (href : DenseMapRefines dm m) (hk : InRange dm.lo dm.cap k) :
    DenseMapRefines (denseSet dm k v) (mapSet m k v) := by
  have hrb : inRangeBool dm.lo dm.cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hk
  have hlt : (k - dm.lo).toNat < dm.cap := inRange_offset_lt hk
  have hltVals : (k - dm.lo).toNat < dm.vals.length := by rw [href.vals_len]; exact hlt
  have hltPres : (k - dm.lo).toNat < dm.present.length := by rw [href.present_len]; exact hlt
  refine
    { vals_len := by simp [denseSet, hrb, listSet_length, href.vals_len]
      present_len := by simp [denseSet, hrb, listSet_length, href.present_len]
      keys_in_range := by
        simp only [denseSet, hrb, ↓reduceIte]
        exact mapKeysSat_set href.keys_in_range hk
      lookup_agree := ?_ }
  intro k' hk'
  simp only [denseSet, hrb, ↓reduceIte] at hk' ⊢
  by_cases heq : k = k'
  · subst heq
    rw [listGetD_set_eq dm.present (k - dm.lo).toNat true false hltPres]
    rw [listGetD_set_eq dm.vals (k - dm.lo).toNat v 0 hltVals]
    simp [mapGet_set_eq]
  · have hidxNe : (k - dm.lo).toNat ≠ (k' - dm.lo).toNat :=
      inRange_offset_inj hk hk' heq
    rw [listGetD_set_ne dm.present _ _ true false hidxNe]
    rw [listGetD_set_ne dm.vals _ _ v 0 hidxNe]
    rw [mapGet_set_ne m k k' v heq]
    exact href.lookup_agree k' hk'

/-- Removal Refinement: `denseRemove dm k` refines `mapRemove m k` for ANY key `k`. -/
theorem denseRemove_refines {dm : DenseMap} {m : ImmMap} (href : DenseMapRefines dm m) (k : Int) :
    DenseMapRefines (denseRemove dm k) (mapRemove m k) := by
  by_cases hk : InRange dm.lo dm.cap k
  · have hrb : inRangeBool dm.lo dm.cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hk
    have hltPres : (k - dm.lo).toNat < dm.present.length := by
      rw [href.present_len]; exact inRange_offset_lt hk
    refine
      { vals_len := by simp [denseRemove, hrb, href.vals_len]
        present_len := by simp [denseRemove, hrb, listSet_length, href.present_len]
        keys_in_range := by
          simp only [denseRemove, hrb, ↓reduceIte]
          exact mapKeysSat_remove href.keys_in_range
        lookup_agree := ?_ }
    intro k' hk'
    simp only [denseRemove, hrb, ↓reduceIte] at hk' ⊢
    by_cases heq : k = k'
    · subst heq
      rw [listGetD_set_eq dm.present (k - dm.lo).toNat false false hltPres]
      simp [mapGet_remove_eq]
    · have hidxNe : (k - dm.lo).toNat ≠ (k' - dm.lo).toNat :=
        inRange_offset_inj hk hk' heq
      rw [listGetD_set_ne dm.present _ _ false false hidxNe]
      rw [mapGet_remove_ne m k k' heq]
      exact href.lookup_agree k' hk'
  · have hrb : inRangeBool dm.lo dm.cap k = false := by
      cases h : inRangeBool dm.lo dm.cap k
      · rfl
      · exact absurd ((inRangeBool_eq_true_iff _ _ _).mp h) hk
    refine
      { vals_len := by simp [denseRemove, hrb, href.vals_len]
        present_len := by simp [denseRemove, hrb, href.present_len]
        keys_in_range := by
          simp only [denseRemove, hrb, Bool.false_eq_true, ↓reduceIte]
          exact mapKeysSat_remove href.keys_in_range
        lookup_agree := ?_ }
    intro k' hk'
    simp only [denseRemove, hrb, Bool.false_eq_true, ↓reduceIte] at hk' ⊢
    have hne : k ≠ k' := fun h => hk (h ▸ hk')
    rw [mapGet_remove_ne m k k' hne]
    exact href.lookup_agree k' hk'

/-- Multi-step map update operations for trace simulation. -/
inductive MapOp where
  | set (k v : Int)
  | remove (k : Int)
  deriving DecidableEq, Repr

/-- Apply a trace of map ops to a sparse `ImmMap`. -/
def execSparseTrace (m : ImmMap) : List MapOp → ImmMap
  | [] => m
  | .set k v :: rest => execSparseTrace (mapSet m k v) rest
  | .remove k :: rest => execSparseTrace (mapRemove m k) rest

/-- Apply a trace of map ops to a `DenseMap`. -/
def execDenseTrace (dm : DenseMap) : List MapOp → DenseMap
  | [] => dm
  | .set k v :: rest => execDenseTrace (denseSet dm k v) rest
  | .remove k :: rest => execDenseTrace (denseRemove dm k) rest

/-- All `.set` operations in a trace target keys inside `[lo, lo + cap)`. -/
def TraceInRange (lo : Int) (cap : Nat) : List MapOp → Prop
  | [] => True
  | .set k _ :: rest => InRange lo cap k ∧ TraceInRange lo cap rest
  | .remove _ :: rest => TraceInRange lo cap rest

/-- Multi-Step Trace Simulation Theorem for Dense Direct-Index Maps. -/
theorem denseTrace_refines {dm : DenseMap} {m : ImmMap} {ops : List MapOp}
    (href : DenseMapRefines dm m) (hr : TraceInRange dm.lo dm.cap ops) :
    DenseMapRefines (execDenseTrace dm ops) (execSparseTrace m ops) := by
  induction ops generalizing dm m with
  | nil => exact href
  | cons op rest ih =>
    cases op with
    | set k v =>
      rcases hr with ⟨hk, hrest⟩
      have hrb : inRangeBool dm.lo dm.cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hk
      have hlo : (denseSet dm k v).lo = dm.lo := by simp [denseSet, hrb]
      have hcap : (denseSet dm k v).cap = dm.cap := by simp [denseSet, hrb]
      apply ih (denseSet_refines href hk)
      rw [hlo, hcap]
      exact hrest
    | remove k =>
      have hlo : (denseRemove dm k).lo = dm.lo := by
        unfold denseRemove; split <;> rfl
      have hcap : (denseRemove dm k).cap = dm.cap := by
        unfold denseRemove; split <;> rfl
      apply ih (denseRemove_refines href k)
      rw [hlo, hcap]
      exact hr

/-- End-to-End Direct-Index Map Specialization Soundness Theorem:
    Starting from empty, any bounded-key trace produces identical `get` and `contains`
    results on the dense flat array as on the sparse immutable map for every `k : Int`. -/
theorem directIndexMap_specialization_sound (lo : Int) (cap : Nat) (ops : List MapOp)
    (hr : TraceInRange lo cap ops) (k : Int) :
    denseGet (execDenseTrace (denseEmpty lo cap) ops) k =
      mapGet (execSparseTrace mapEmpty ops) k ∧
    denseContains (execDenseTrace (denseEmpty lo cap) ops) k =
      mapContains (execSparseTrace mapEmpty ops) k := by
  have href := denseTrace_refines (denseEmpty_refines lo cap) hr
  exact ⟨denseGet_sound href k, denseContains_sound href k⟩

/-! ============================================================================
    Part 6: Dense Bounded Histogram & Commutative-Monoid Reducer Specialization
    ============================================================================ -/

/-- Sparse map-based keyed reducer (e.g. `for (k, w) in xs { m = m.set(k, op(m.getOr(k, id), w)) }`). -/
def sparseReduce (op : Int → Int → Int) (id : Int) (m : ImmMap) : List (Int × Int) → ImmMap
  | [] => m
  | (k, w) :: rest =>
    let cur := mapGetOr m k id
    sparseReduce op id (mapSet m k (op cur w)) rest

/-- Dense direct-indexed flat-array reducer (zero presence bitmap needed: initialized to `id`). -/
def denseReduceStep (op : Int → Int → Int) (id : Int) (lo : Int) (cap : Nat)
    (buckets : List Int) (k w : Int) : List Int :=
  if inRangeBool lo cap k then
    let idx := (k - lo).toNat
    let cur := listGetD buckets idx id
    listSet buckets idx (op cur w)
  else
    buckets

def denseReduce (op : Int → Int → Int) (id : Int) (lo : Int) (cap : Nat)
    (buckets : List Int) : List (Int × Int) → List Int
  | [] => buckets
  | (k, w) :: rest =>
    denseReduce op id lo cap (denseReduceStep op id lo cap buckets k w) rest

/-- Lookup a bucket in the dense reducer array (returns `id` out of range). -/
def denseReduceGet (id : Int) (lo : Int) (cap : Nat) (buckets : List Int) (k : Int) : Int :=
  if inRangeBool lo cap k then
    listGetD buckets (k - lo).toNat id
  else
    id

/-- Refinement invariant between flat reducer buckets and a sparse `ImmMap`. -/
structure DenseRedRefines (id : Int) (lo : Int) (cap : Nat)
    (buckets : List Int) (m : ImmMap) : Prop where
  len_eq : buckets.length = cap
  keys_in_range : mapKeysSat (InRange lo cap) m
  val_agree : ∀ k, denseReduceGet id lo cap buckets k = mapGetOr m k id

theorem denseRed_init_refines (id : Int) (lo : Int) (cap : Nat) :
    DenseRedRefines id lo cap (List.replicate cap id) mapEmpty where
  len_eq := List.length_replicate
  keys_in_range := mapKeysSat_empty (InRange lo cap)
  val_agree := by
    intro k
    unfold denseReduceGet
    by_cases hr : InRange lo cap k
    · have hrb : inRangeBool lo cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hr
      have hlt := inRange_offset_lt hr
      simp [hrb, listGetD_replicate cap id id (k - lo).toNat hlt, mapGetOr_empty]
    · have hrb : inRangeBool lo cap k = false := by
        cases h : inRangeBool lo cap k
        · rfl
        · exact absurd ((inRangeBool_eq_true_iff _ _ _).mp h) hr
      simp [hrb, mapGetOr_empty]

theorem denseRed_step_refines {op : Int → Int → Int} {id lo : Int} {cap : Nat}
    {buckets : List Int} {m : ImmMap} {k w : Int}
    (href : DenseRedRefines id lo cap buckets m) (hk : InRange lo cap k) :
    DenseRedRefines id lo cap
      (denseReduceStep op id lo cap buckets k w)
      (mapSet m k (op (mapGetOr m k id) w)) := by
  have hrb : inRangeBool lo cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hk
  have hlt : (k - lo).toNat < buckets.length := by
    rw [href.len_eq]; exact inRange_offset_lt hk
  have hcur : listGetD buckets (k - lo).toNat id = mapGetOr m k id := by
    have ha := href.val_agree k
    simp [denseReduceGet, hrb] at ha
    exact ha
  refine
    { len_eq := by simp [denseReduceStep, hrb, listSet_length, href.len_eq]
      keys_in_range := mapKeysSat_set href.keys_in_range hk
      val_agree := ?_ }
  intro k'
  unfold denseReduceGet denseReduceStep
  simp only [hrb, ↓reduceIte]
  by_cases heq : k = k'
  · subst heq
    simp only [hrb, ↓reduceIte]
    rw [listGetD_set_eq buckets (k - lo).toNat (op (listGetD buckets (k - lo).toNat id) w) id hlt]
    rw [hcur, mapGetOr_set_eq]
  · rw [mapGetOr_set_ne m k k' _ id heq]
    by_cases hk' : InRange lo cap k'
    · have hrb' : inRangeBool lo cap k' = true := (inRangeBool_eq_true_iff _ _ _).mpr hk'
      have hidxNe := inRange_offset_inj hk hk' heq
      simp only [hrb', ↓reduceIte]
      rw [listGetD_set_ne buckets _ _ _ id hidxNe]
      have ha := href.val_agree k'
      simp [denseReduceGet, hrb'] at ha
      exact ha
    · have hrb' : inRangeBool lo cap k' = false := by
        cases h : inRangeBool lo cap k'
        · rfl
        · exact absurd ((inRangeBool_eq_true_iff _ _ _).mp h) hk'
      simp only [hrb', Bool.false_eq_true, ↓reduceIte]
      have ha := href.val_agree k'
      simp [denseReduceGet, hrb'] at ha
      exact ha

/-- Main Reducer Specialization Theorem:
    For any input stream `xs` whose keys lie in `[lo, lo + cap)`, the dense flat-array reducer
    computes the exact same per-key aggregate as the sparse immutable map reducer. -/
theorem denseReduce_fold_sound (op : Int → Int → Int) (id lo : Int) (cap : Nat)
    (xs : List (Int × Int)) (hxs : ∀ p, p ∈ xs → InRange lo cap p.1) :
    ∀ k, denseReduceGet id lo cap (denseReduce op id lo cap (List.replicate cap id) xs) k =
      mapGetOr (sparseReduce op id mapEmpty xs) k id := by
  suffices hgen : ∀ buckets m, DenseRedRefines id lo cap buckets m →
      DenseRedRefines id lo cap (denseReduce op id lo cap buckets xs) (sparseReduce op id m xs) by
    exact (hgen _ _ (denseRed_init_refines id lo cap)).val_agree
  induction xs with
  | nil =>
    intro buckets m href
    exact href
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    intro buckets m href
    have hk : InRange lo cap k := hxs (k, w) (List.Mem.head rest)
    have hrest : ∀ q, q ∈ rest → InRange lo cap q.1 :=
      fun q hq => hxs q (List.Mem.tail (k, w) hq)
    exact ih hrest _ _ (denseRed_step_refines href hk)

/-- Specialized frequency histogram over a stream of integer keys. -/
def sparseHist (keys : List Int) : ImmMap :=
  sparseReduce (· + ·) 0 mapEmpty (keys.map (fun k => (k, 1)))

def denseHist (lo : Int) (cap : Nat) (keys : List Int) : List Int :=
  denseReduce (· + ·) 0 lo cap (List.replicate cap 0) (keys.map (fun k => (k, 1)))

/-- Main Histogram Specialization Soundness Theorem. -/
theorem denseHist_sound (lo : Int) (cap : Nat) (keys : List Int)
    (hkeys : ∀ k, k ∈ keys → InRange lo cap k) (q : Int) :
    denseReduceGet 0 lo cap (denseHist lo cap keys) q = mapGetOr (sparseHist keys) q 0 := by
  unfold denseHist sparseHist
  apply denseReduce_fold_sound
  intro p hp
  rw [List.mem_map] at hp
  rcases hp with ⟨k, hk, heq⟩
  subst heq
  exact hkeys k hk

/-- Sum of all buckets in a flat integer array. -/
def listSum : List Int → Int
  | [] => 0
  | x :: rest => x + listSum rest

theorem listSum_replicate_zero (n : Nat) : listSum (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [List.replicate, listSum, ih]

theorem listSum_set_add (xs : List Int) (i : Nat) (delta : Int) (hlt : i < xs.length) :
    listSum (listSet xs i (listGetD xs i 0 + delta)) = listSum xs + delta := by
  induction xs generalizing i with
  | nil => cases hlt
  | cons x rest ih =>
    cases i with
    | zero =>
      simp [listSet, listGetD, listSum]
      omega
    | succ n =>
      simp [listSet, listGetD, listSum]
      rw [ih n (Nat.lt_of_succ_lt_succ hlt)]
      omega

/-- Conservation of Total Count: The sum of all dense histogram buckets equals `keys.length`. -/
theorem denseHist_total_count (lo : Int) (cap : Nat) (keys : List Int)
    (hkeys : ∀ k, k ∈ keys → InRange lo cap k) :
    listSum (denseHist lo cap keys) = Int.ofNat keys.length := by
  unfold denseHist
  suffices hgen : ∀ buckets, buckets.length = cap →
      listSum (denseReduce (· + ·) 0 lo cap buckets (keys.map (fun k => (k, 1)))) =
        listSum buckets + Int.ofNat keys.length by
    rw [hgen (List.replicate cap 0) List.length_replicate, listSum_replicate_zero]
    omega
  induction keys with
  | nil =>
    intro buckets _
    simp [denseReduce]
  | cons k rest ih =>
    intro buckets hlen
    have hk : InRange lo cap k := hkeys k (List.Mem.head rest)
    have hrest : ∀ k', k' ∈ rest → InRange lo cap k' :=
      fun k' hm => hkeys k' (List.Mem.tail k hm)
    have hrb : inRangeBool lo cap k = true := (inRangeBool_eq_true_iff _ _ _).mpr hk
    have hlt : (k - lo).toNat < buckets.length := by rw [hlen]; exact inRange_offset_lt hk
    simp only [List.map, denseReduce, denseReduceStep, hrb, ↓reduceIte]
    rw [ih hrest _ (by rw [listSet_length, hlen])]
    rw [listSum_set_add buckets (k - lo).toNat 1 hlt]
    simp only [List.length_cons, Int.ofNat_eq_natCast]
    omega

/-- Monoid specification for chunked / parallel histogram merging. -/
structure CommMonoid (op : Int → Int → Int) (id : Int) : Prop where
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  comm : ∀ a b, op a b = op b a
  left_id : ∀ a, op id a = a
  right_id : ∀ a, op a id = a

/-- Bucket-wise merge of two dense reducer arrays (`zipWith op`). -/
def denseMerge (op : Int → Int → Int) : List Int → List Int → List Int
  | x :: xs, y :: ys => op x y :: denseMerge op xs ys
  | _, _ => []

theorem denseMerge_length (op : Int → Int → Int) (xs ys : List Int) (h : xs.length = ys.length) :
    (denseMerge op xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [denseMerge] at *
  | cons x rest ih =>
    cases ys with
    | nil => cases h
    | cons y rest' =>
      simp [denseMerge]
      exact ih rest' (Nat.succ.inj h)

theorem listGetD_denseMerge (op : Int → Int → Int) (id : Int) (xs ys : List Int) (i : Nat)
    (hl : xs.length = ys.length) (hlt : i < xs.length) :
    listGetD (denseMerge op xs ys) i id = op (listGetD xs i id) (listGetD ys i id) := by
  induction xs generalizing ys i with
  | nil => cases hlt
  | cons x rest ih =>
    cases ys with
    | nil => cases hl
    | cons y rest' =>
      cases i with
      | zero => rfl
      | succ n =>
        simp [denseMerge, listGetD]
        exact ih rest' n (Nat.succ.inj hl) (Nat.lt_of_succ_lt_succ hlt)

theorem denseReduce_length (op : Int → Int → Int) (id lo : Int) (cap : Nat)
    (buckets : List Int) (xs : List (Int × Int)) :
    (denseReduce op id lo cap buckets xs).length = buckets.length := by
  induction xs generalizing buckets with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [denseReduce]
    rw [ih]
    unfold denseReduceStep
    split
    · exact listSet_length buckets _ _
    · rfl

theorem denseReduce_append (op : Int → Int → Int) (id lo : Int) (cap : Nat)
    (buckets : List Int) (xs ys : List (Int × Int)) :
    denseReduce op id lo cap buckets (xs ++ ys) =
      denseReduce op id lo cap (denseReduce op id lo cap buckets xs) ys := by
  induction xs generalizing buckets with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [List.cons_append, denseReduce]
    exact ih _

theorem denseReduce_shift_bucket {op : Int → Int → Int} {id lo : Int} {cap : Nat}
    (hm : CommMonoid op id) (xs : List (Int × Int)) (b1 b2 : List Int)
    (h1 : b1.length = cap) (h2 : b2.length = cap) (i : Nat) (hlt : i < cap) :
    listGetD (denseReduce op id lo cap (denseMerge op b1 b2) xs) i id =
      op (listGetD b1 i id) (listGetD (denseReduce op id lo cap b2 xs) i id) := by
  induction xs generalizing b1 b2 with
  | nil =>
    simp only [denseReduce]
    have hl : b1.length = b2.length := by rw [h1, h2]
    have hlt1 : i < b1.length := by rw [h1]; exact hlt
    exact listGetD_denseMerge op id b1 b2 i hl hlt1
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [denseReduce]
    by_cases hrb : inRangeBool lo cap k = true
    · have hk : InRange lo cap k := (inRangeBool_eq_true_iff _ _ _).mp hrb
      have hidxLt : (k - lo).toNat < cap := inRange_offset_lt hk
      have hlenM : (denseMerge op b1 b2).length = cap := by
        rw [denseMerge_length op b1 b2 (by rw [h1, h2]), h1]
      have hstepEq :
          denseReduceStep op id lo cap (denseMerge op b1 b2) k w =
            denseMerge op b1 (denseReduceStep op id lo cap b2 k w) := by
        have hlenL : (denseReduceStep op id lo cap (denseMerge op b1 b2) k w).length = cap := by
          simp [denseReduceStep, hrb, listSet_length, hlenM]
        have hlenR : (denseMerge op b1 (denseReduceStep op id lo cap b2 k w)).length = cap := by
          rw [denseMerge_length op b1 _ (by simp [denseReduceStep, hrb, listSet_length, h1, h2]), h1]
        apply List.ext_getElem (by rw [hlenL, hlenR])
        intro j hj1 hj2
        have hjCap : j < cap := by rw [hlenL] at hj1; exact hj1
        have hgetEq : ∀ (l : List Int) (idx : Nat) (hj : idx < l.length), l[idx] = listGetD l idx id := by
          intro l
          induction l with
          | nil => intro idx hj; cases hj
          | cons x tl ihl =>
            intro idx hj
            cases idx with
            | zero => rfl
            | succ m => exact ihl m (Nat.lt_of_succ_lt_succ hj)
        rw [hgetEq _ j hj1, hgetEq _ j hj2]
        rw [listGetD_denseMerge op id b1 _ j
          (by simp [denseReduceStep, hrb, listSet_length, h1, h2]) (by rw [h1]; exact hjCap)]
        simp only [denseReduceStep, hrb, ↓reduceIte]
        by_cases hji : (k - lo).toNat = j
        · subst hji
          rw [listGetD_set_eq (denseMerge op b1 b2) _ _ id (by rw [hlenM]; exact hjCap)]
          rw [listGetD_set_eq b2 _ _ id (by rw [h2]; exact hjCap)]
          rw [listGetD_denseMerge op id b1 b2 _ (by rw [h1, h2]) (by rw [h1]; exact hjCap)]
          exact hm.assoc _ _ _
        · rw [listGetD_set_ne (denseMerge op b1 b2) _ _ _ id hji]
          rw [listGetD_set_ne b2 _ _ _ id hji]
          exact listGetD_denseMerge op id b1 b2 j (by rw [h1, h2]) (by rw [h1]; exact hjCap)
      rw [hstepEq]
      exact ih b1 (denseReduceStep op id lo cap b2 k w) h1
        (by simp [denseReduceStep, hrb, listSet_length, h2])
    · have hrbF : inRangeBool lo cap k = false := by
        cases h : inRangeBool lo cap k
        · rfl
        · exact absurd h hrb
      simp only [denseReduceStep, hrbF, Bool.false_eq_true, ↓reduceIte]
      exact ih b1 b2 h1 h2

/-- Main Parallel/Chunked Merge Soundness Theorem:
    For any commutative monoid `(op, id)` (e.g., `(+, 0)` for histograms/sums),
    splitting the input stream `xs ++ ys` into two dense reducers and merging bucket-wise
    produces the exact same result for every key `k` as sequential reduction. -/
theorem denseReduce_chunk_merge_sound {op : Int → Int → Int} {id : Int}
    (hm : CommMonoid op id) (lo : Int) (cap : Nat) (xs ys : List (Int × Int)) (k : Int) :
    denseReduceGet id lo cap
      (denseMerge op
        (denseReduce op id lo cap (List.replicate cap id) xs)
        (denseReduce op id lo cap (List.replicate cap id) ys)) k =
    denseReduceGet id lo cap
      (denseReduce op id lo cap (List.replicate cap id) (xs ++ ys)) k := by
  rw [denseReduce_append]
  unfold denseReduceGet
  by_cases hrb : inRangeBool lo cap k = true
  · simp only [hrb, ↓reduceIte]
    have hk : InRange lo cap k := (inRangeBool_eq_true_iff _ _ _).mp hrb
    have hlt : (k - lo).toNat < cap := inRange_offset_lt hk
    let b1 := denseReduce op id lo cap (List.replicate cap id) xs
    let b2 := denseReduce op id lo cap (List.replicate cap id) ys
    have hb1 : b1.length = cap := by
      rw [denseReduce_length, List.length_replicate]
    have hb2 : b2.length = cap := by
      rw [denseReduce_length, List.length_replicate]
    rw [listGetD_denseMerge op id b1 b2 _ (by rw [hb1, hb2]) (by rw [hb1]; exact hlt)]
    have hmergeId : denseMerge op b1 (List.replicate cap id) = b1 := by
      have hlenM : (denseMerge op b1 (List.replicate cap id)).length = b1.length :=
        denseMerge_length op b1 (List.replicate cap id) (by rw [hb1, List.length_replicate])
      apply List.ext_getElem hlenM
      intro j hj1 hj2
      have hgetEq : ∀ (l : List Int) (idx : Nat) (hj : idx < l.length), l[idx] = listGetD l idx id := by
        intro l
        induction l with
        | nil => intro idx hj; cases hj
        | cons x tl ihl =>
          intro idx hj
          cases idx with
          | zero => rfl
          | succ m => exact ihl m (Nat.lt_of_succ_lt_succ hj)
      rw [hgetEq _ j hj1, hgetEq _ j hj2]
      rw [listGetD_denseMerge op id b1 (List.replicate cap id) j
        (by rw [hb1, List.length_replicate]) hj2]
      rw [listGetD_replicate cap id id j (by rw [← hb1]; exact hj2)]
      exact hm.right_id _
    have hshift := denseReduce_shift_bucket (lo := lo) hm ys b1 (List.replicate cap id) hb1
      List.length_replicate (k - lo).toNat hlt
    rw [hmergeId] at hshift
    exact hshift.symm
  · simp [hrb]

/-- Addition over `Int` with identity `0` forms a `CommMonoid`. -/
theorem intAdd_commMonoid : CommMonoid (· + ·) 0 where
  assoc := Int.add_assoc
  comm := Int.add_comm
  left_id := Int.zero_add
  right_id := Int.add_zero

/-- Corollary: Chunked parallel histogram merge is exact. -/
theorem denseHist_chunk_merge_sound (lo : Int) (cap : Nat) (xs ys : List Int) (k : Int) :
    denseReduceGet 0 lo cap
      (denseMerge (· + ·) (denseHist lo cap xs) (denseHist lo cap ys)) k =
    denseReduceGet 0 lo cap (denseHist lo cap (xs ++ ys)) k := by
  unfold denseHist
  rw [List.map_append]
  exact denseReduce_chunk_merge_sound intAdd_commMonoid lo cap _ _ k

/-! ============================================================================
    Part 7: `@cryptosafe` Constant-Time Address-Trace Non-Interference Gate
    ============================================================================ -/

/-- Memory-access address trace observed by a cache-timing adversary. -/
abbrev AddrTrace := List Nat

/-- Direct-indexed lookup returning both result and memory-access trace. -/
def denseGetWithTrace (dm : DenseMap) (k : Int) : LookupRes × AddrTrace :=
  if inRangeBool dm.lo dm.cap k then
    let idx := (k - dm.lo).toNat
    let res := if listGetD dm.present idx false then .found (listGetD dm.vals idx 0) else .notFound
    (res, [idx])
  else
    (.notFound, [])

/-- Constant-time full-scan lookup over `[0, cap)` (used inside `@cryptosafe` regions).
    Always touches every slot `0, 1, ..., cap - 1` regardless of the secret key `k`. -/
def ctScanLoop (dm : DenseMap) (k : Int) (i : Nat) (acc : LookupRes) : LookupRes × AddrTrace :=
  match i with
  | 0 => (acc, [])
  | n + 1 =>
    let idx := dm.cap - (n + 1)
    let hit := inRangeBool dm.lo dm.cap k && ((k - dm.lo).toNat == idx) && listGetD dm.present idx false
    let acc' := if hit then .found (listGetD dm.vals idx 0) else acc
    let (res, tr) := ctScanLoop dm k n acc'
    (res, idx :: tr)

def ctScanGet (dm : DenseMap) (k : Int) : LookupRes × AddrTrace :=
  ctScanLoop dm k dm.cap .notFound

/-- Constant-Time Non-Interference Theorem:
    `ctScanGet`'s memory-access trace is 100% independent of the secret key `k`. -/
theorem ctScanLoop_trace_independent (dm : DenseMap) (k1 k2 : Int) (i : Nat)
    (acc1 acc2 : LookupRes) :
    (ctScanLoop dm k1 i acc1).2 = (ctScanLoop dm k2 i acc2).2 := by
  induction i generalizing acc1 acc2 with
  | zero => rfl
  | succ n ih =>
    simp only [ctScanLoop]
    exact congrArg (List.cons (dm.cap - (n + 1))) (ih _ _)

theorem ctScanGet_trace_noninterference (dm : DenseMap) (k1 k2 : Int) :
    (ctScanGet dm k1).2 = (ctScanGet dm k2).2 :=
  ctScanLoop_trace_independent dm k1 k2 dm.cap .notFound .notFound

/-- Functional Equivalence of `ctScanGet` and `denseGet`:
    The `@cryptosafe` constant-time scan computes the exact same lookup result as `denseGet`. -/
theorem ctScanLoop_val_sound (dm : DenseMap) (k : Int) (i : Nat) (hi : i ≤ dm.cap)
    (acc : LookupRes)
    (hacc :
      if inRangeBool dm.lo dm.cap k then
        let target := (k - dm.lo).toNat
        if target < dm.cap - i then
          acc = (if listGetD dm.present target false then .found (listGetD dm.vals target 0) else .notFound)
        else
          acc = .notFound
      else
        acc = .notFound) :
    (ctScanLoop dm k i acc).1 = denseGet dm k := by
  induction i generalizing acc with
  | zero =>
    simp only [ctScanLoop]
    unfold denseGet
    by_cases hrb : inRangeBool dm.lo dm.cap k = true
    · have hk : InRange dm.lo dm.cap k := (inRangeBool_eq_true_iff _ _ _).mp hrb
      have hlt : (k - dm.lo).toNat < dm.cap := inRange_offset_lt hk
      simp only [hrb, ↓reduceIte, Nat.sub_zero, hlt] at hacc ⊢
      exact hacc
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
      exact hacc
  | succ n ih =>
    simp only [ctScanLoop]
    apply ih (Nat.le_of_succ_le hi)
    by_cases hrb : inRangeBool dm.lo dm.cap k = true
    · simp only [hrb, ↓reduceIte, Bool.true_and] at hacc ⊢
      have hstep : dm.cap - n = (dm.cap - (n + 1)) + 1 := by omega
      by_cases hltPrev : (k - dm.lo).toNat < dm.cap - (n + 1)
      · have hne : ((k - dm.lo).toNat == dm.cap - (n + 1)) = false := by
          apply beq_false_of_ne; omega
        have hltNext : (k - dm.lo).toNat < dm.cap - n := by omega
        simp only [hltPrev, ↓reduceIte] at hacc
        simp only [hltNext, ↓reduceIte, hne, Bool.false_and, Bool.false_eq_true]
        exact hacc
      · simp only [hltPrev, ↓reduceIte] at hacc
        by_cases heq : (k - dm.lo).toNat = dm.cap - (n + 1)
        · have hltNext : (k - dm.lo).toNat < dm.cap - n := by omega
          simp only [hltNext, ↓reduceIte, ← heq, beq_self_eq_true, Bool.true_and]
          cases hp : listGetD dm.present (k - dm.lo).toNat false
          · simp [hacc]
          · simp
        · have hnotLtNext : ¬((k - dm.lo).toNat < dm.cap - n) := by omega
          have hbeq : ((k - dm.lo).toNat == dm.cap - (n + 1)) = false := beq_false_of_ne heq
          simp only [hnotLtNext, ↓reduceIte, hbeq, Bool.false_and, Bool.false_eq_true]
          exact hacc
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at hacc ⊢
      exact hacc

theorem ctScanGet_val_eq_denseGet (dm : DenseMap) (k : Int) :
    (ctScanGet dm k).1 = denseGet dm k := by
  apply ctScanLoop_val_sound dm k dm.cap (Nat.le_refl _) .notFound
  by_cases hrb : inRangeBool dm.lo dm.cap k = true
  · simp [hrb]
  · simp [hrb]

/-! ============================================================================
    Part 8: Negative Counterexample & Boundary Necessity Theorems
    ============================================================================ -/

/-- CE1 (CSE without register-overwrite invalidation):
    If a CSE pass fails to kill cached entries when `m` is overwritten,
    reusing the stale lookup result violates semantic equivalence. -/
theorem ce1_cse_without_kill_unsound :
    ∃ (env : Env) (m k r1 r2 : VReg),
      let orig : List Instr :=
        [ .mapEmpty m
        , .constInt k 7
        , .mapGet r1 m k
        , .mapSet m m k k
        , .mapGet r2 m k ]
      let buggy : List Instr :=
        [ .mapEmpty m
        , .constInt k 7
        , .mapGet r1 m k
        , .mapSet m m k k
        , .copy r2 r1 ]
      evalBlock env buggy ≠ evalBlock env orig := by
  refine ⟨fun _ => none, 0, 1, 2, 3, ?_⟩
  dsimp only
  intro h
  have hget : (evalBlock (fun _ => none)
      [ .mapEmpty 0, .constInt 1 7, .mapGet 2 0 1, .mapSet 0 0 1 1, .copy 3 2 ]).bind
      (fun e => e 3) =
      (evalBlock (fun _ => none)
      [ .mapEmpty 0, .constInt 1 7, .mapGet 2 0 1, .mapSet 0 0 1 1, .mapGet 3 0 1 ]).bind
      (fun e => e 3) := congrArg (fun o => o.bind (fun e => e 3)) h
  revert hget
  decide

/-- CE2 (CSE under in-place mutation of the underlying map):
    If `mapSet` mutated the map in place instead of being pure immutable,
    reusing a lookup after an intervening write to the same map would return a stale value. -/
theorem ce2_mutable_map_cse_unsound :
    ∃ (m : ImmMap) (k v : Int),
      mapGet m k ≠ mapGet (mapSet m k v) k := by
  refine ⟨mapEmpty, 1, 42, ?_⟩
  decide

/-- CE3 (Map load-forwarding without disjoint-key check):
    Bypassing `mapSet m k1 v` to read `mapGet m k2` is unsound when `k1 = k2`. -/
theorem ce3_map_fwd_alias_key_unsound :
    ∃ (m : ImmMap) (k1 k2 v : Int),
      k1 = k2 ∧ mapGet (mapSet m k1 v) k2 ≠ mapGet m k2 := by
  refine ⟨mapEmpty, 5, 5, 99, rfl, ?_⟩
  decide

/-- CE4 (Array load-forwarding without in-bounds guarantee):
    Forwarding `arrGet` to `.ok v` after an out-of-bounds `arrSet` fails because
    `arrSet` returns `none` (traps) on OOB indices. -/
theorem ce4_arr_fwd_oob_unsound :
    ∃ (a : ImmArr) (idx v : Int),
      arrSet a idx v = none ∧ arrGet a idx ≠ .ok v := by
  refine ⟨[10, 20], 2, 99, ?_, ?_⟩ <;> decide

/-- CE5 (Dense direct-index map without upper-bound side condition `k < lo + cap`):
    Inserting a key `k ≥ lo + cap` drops the binding in `DenseMap` while `ImmMap` retains it. -/
theorem ce5_dense_map_missing_upper_bound_unsound :
    ∃ (lo : Int) (cap : Nat) (k v : Int),
      lo ≤ k ∧ ¬(k < lo + Int.ofNat cap) ∧
      denseGet (denseSet (denseEmpty lo cap) k v) k ≠ mapGet (mapSet mapEmpty k v) k := by
  refine ⟨0, 4, 4, 77, by decide, by decide, ?_⟩
  decide

/-- CE6 (Dense direct-index map without lower-bound side condition `lo ≤ k`):
    Without checking `lo ≤ k`, clamping `(k - lo).toNat` aliases `k = lo - 1` onto slot `0` (`lo`),
    corrupting bucket `lo`! -/
theorem ce6_dense_map_unchecked_lower_bound_corrupts_slot0 :
    let lo : Int := 10
    let kBad : Int := 9
    let idxBad := (kBad - lo).toNat
    let idxLo := (lo - lo).toNat
    kBad ≠ lo ∧ idxBad = idxLo := by
  decide

/-- CE7 (Dense key-optional map without presence bitset):
    If `0` is used as an empty sentinel instead of a `present : List Bool` bitmap,
    storing value `0` at key `k` cannot be distinguished from `#notFound`. -/
theorem ce7_dense_map_without_presence_bitmap_unsound :
    let m := mapSet mapEmpty 2 0
    mapGet m 2 = .found 0 ∧ mapContains m 2 = true ∧
    listGetD (listSet (List.replicate 4 0) 2 0) 2 0 = 0 ∧
    listGetD (List.replicate 4 0) 2 0 = 0 := by
  decide

/-- CE8 (Chunked parallel reducer merge with non-commutative/non-associative operator):
    Subtraction is not associative/commutative, so bucket-wise `denseMerge (· - ·)`
    disagrees with sequential reduction on `xs ++ ys`. -/
theorem ce8_non_monoid_chunk_merge_unsound :
    let xs : List (Int × Int) := [(0, 10)]
    let ys : List (Int × Int) := [(0, 3), (0, 2)]
    denseReduceGet 0 0 2
      (denseMerge (· - ·)
        (denseReduce (· - ·) 0 0 2 (List.replicate 2 0) xs)
        (denseReduce (· - ·) 0 0 2 (List.replicate 2 0) ys)) 0 ≠
    denseReduceGet 0 0 2
      (denseReduce (· - ·) 0 0 2 (List.replicate 2 0) (xs ++ ys)) 0 := by
  decide

/-- CE9 (`@cryptosafe` direct-index address leakage):
    Direct-indexed lookup reveals secret keys `k1 = 0` vs `k2 = 1` through distinct
    cache-line/address traces, proving the `@cryptosafe` gate is necessary. -/
theorem ce9_direct_index_leaks_secret_key :
    let dm := denseSet (denseSet (denseEmpty 0 4) 0 11) 1 22
    (denseGetWithTrace dm 0).2 ≠ (denseGetWithTrace dm 1).2 := by
  decide

/-! ============================================================================
    Part 9: Executable Kernel-Checked Positive Witnesses
    ============================================================================ -/

/-- Witness 1: `csePass` elides duplicate `mapGet` and `arrGet` into `copy` instructions. -/
theorem witness1_cse_elides_redundant_lookups :
    let prog : List Instr :=
      [ .mapEmpty 0
      , .constInt 1 3
      , .constInt 2 100
      , .mapSet 3 0 1 2
      , .mapGet 4 3 1
      , .mapGet 5 3 1
      , .arrMake 6 1 2
      , .arrGet 7 6 1
      , .arrGet 8 6 1 ]
    csePass [] prog =
      [ .mapEmpty 0
      , .constInt 1 3
      , .constInt 2 100
      , .mapSet 3 0 1 2
      , .mapGet 4 3 1
      , .copy 5 4
      , .arrMake 6 1 2
      , .arrGet 7 6 1
      , .copy 8 7 ] := by
  decide

/-- Witness 2: `fwdPass` forwards `mapSet` -> `mapGet`/`mapContains`, `mapRemove` -> `mapGet`,
    and `arrSet` -> `arrGet`. -/
theorem witness2_fwd_folds_store_to_load :
    let prog : List Instr :=
      [ .mapEmpty 0
      , .constInt 1 5
      , .constInt 2 42
      , .mapSet 3 0 1 2
      , .mapGet 4 3 1
      , .mapContains 5 3 1
      , .mapRemove 6 3 1
      , .mapGet 7 6 1 ]
    fwdPass [] prog =
      [ .mapEmpty 0
      , .constInt 1 5
      , .constInt 2 42
      , .mapSet 3 0 1 2
      , .wrapFound 4 2
      , .constBool 5 true
      , .mapRemove 6 3 1
      , .constLookupNotFound 7 ] := by
  decide

/-- Witness 3: Dense direct-index map with negative lower bound `lo = -3, cap = 6`
    matches sparse `ImmMap` on sets, overwrites, removes, and out-of-range probes. -/
theorem witness3_dense_map_negative_lo_parity :
    let ops : List MapOp := [.set (-3) 10, .set 0 20, .set 2 30, .set 0 25, .remove (-3)]
    let dm := execDenseTrace (denseEmpty (-3) 6) ops
    let sm := execSparseTrace mapEmpty ops
    denseGet dm (-3) = mapGet sm (-3) ∧
    denseGet dm 0 = mapGet sm 0 ∧
    denseGet dm 2 = mapGet sm 2 ∧
    denseGet dm 99 = mapGet sm 99 := by
  decide

/-- Witness 4: Dense histogram + chunked parallel merge + total count conservation. -/
theorem witness4_dense_histogram_chunk_merge_and_sum :
    let xs : List Int := [-2, 0, -2, 1, 0, -2]
    let ys : List Int := [1, 1, -1, 0]
    let hFull := denseHist (-2) 5 (xs ++ ys)
    let hMerged := denseMerge (· + ·) (denseHist (-2) 5 xs) (denseHist (-2) 5 ys)
    hFull = hMerged ∧ listSum hFull = 10 ∧
    denseReduceGet 0 (-2) 5 hFull (-2) = 3 ∧
    denseReduceGet 0 (-2) 5 hFull 0 = 3 ∧
    denseReduceGet 0 (-2) 5 hFull 1 = 3 := by
  decide

/-- Witness 5: `@cryptosafe` full-scan matches `denseGet` and emits identical traces
    for distinct secret keys `k1 = 0` and `k2 = 3`. -/
theorem witness5_cryptosafe_scan_parity_and_ct_trace :
    let dm := denseSet (denseSet (denseEmpty 0 4) 0 11) 3 44
    (ctScanGet dm 0).1 = denseGet dm 0 ∧
    (ctScanGet dm 3).1 = denseGet dm 3 ∧
    (ctScanGet dm 0).2 = [0, 1, 2, 3] ∧
    (ctScanGet dm 0).2 = (ctScanGet dm 3).2 := by
  decide

end ZedVerify.DirectIndexMapHistSound
