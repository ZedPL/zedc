/-
  ZedVerify.StaticRelationalBoundsTotality — Machine-checked zero-trust Lean 4
  soundness proofs for static symbolic relational bounds & totality discharge:
  * `0 ≤ i < xs.len` => `xs[i]` is total (never `#outOfBounds`),
  * `1 ≤ end ≤ xs.len` => `xs[end - 1]` is total (never `#outOfBounds`),
  * Length-preserving operations (`set`, `map`, `array_fill`, and arbitrary
    compositions) preserve length and relational totality facts,
  * `k ∈ m` => `m[k]` is total (never `#notFound`), preserved across inserts,
  * `d ≠ 0` => `div` / `mod` are total (never `#divByZero`),
  * Unified symbolic relational totality checker `dischargeRelational` proved
    sound against concrete checked runtime semantics,
  * Six fail-closed negative control theorems proving off-by-one, negative-index,
    `end = 0` underflow, length-shrinking `pop`, missing-key, and zero-divisor
    cases fault and are rejected by the computable guards.

  Uses Lean 4 core only (`lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.StaticRelationalBoundsTotality

/-- Runtime outcome of a checked totalizable operation. -/
inductive TotalResult (α : Type) where
  | ok (v : α)
  | outOfBounds
  | notFound
  | divByZero
  deriving Repr, DecidableEq

/-- Predicate testing whether a runtime outcome succeeded without faulting. -/
def TotalResult.isOk {α : Type} : TotalResult α → Bool
  | .ok _ => true
  | .outOfBounds => false
  | .notFound => false
  | .divByZero => false

/-- Checked signed-index array read matching Zed `#outOfBounds` semantics. -/
def checkedArrayGet (xs : List Int) (i : Int) : TotalResult Int :=
  if h : 0 ≤ i ∧ i.toNat < xs.length then
    .ok xs[i.toNat]
  else
    .outOfBounds

/-- Length-preserving element update `xs.set(j, v)`. -/
def arraySet (xs : List Int) (j : Nat) (v : Int) : List Int :=
  xs.set j v

/-- Length-preserving elementwise transform `xs.map(f)`. -/
def arrayMap (f : Int → Int) (xs : List Int) : List Int :=
  xs.map f

/-- Fixed-length array constructor `array_fill(n, v)`. -/
def arrayFill (n : Nat) (v : Int) : List Int :=
  List.replicate n v

/-- Checked map lookup `m[k]` matching Zed `#notFound` semantics. -/
def mapLookup (m : List (Int × Int)) (k : Int) : TotalResult Int :=
  match m.find? (fun p => p.1 == k) with
  | some (_, v) => .ok v
  | none => .notFound

/-- Map membership predicate `k in m`. -/
def mapContains (m : List (Int × Int)) (k : Int) : Bool :=
  (m.find? (fun p => p.1 == k)).isSome

/-- Map insertion / overwrite `m.insert(k, v)`. -/
def mapInsert (m : List (Int × Int)) (k v : Int) : List (Int × Int) :=
  (k, v) :: m

/-- Checked integer division `a / d` matching Zed `#divByZero` semantics. -/
def checkedDiv (a d : Int) : TotalResult Int :=
  if d == 0 then .divByZero else .ok (a / d)

/-- Checked integer modulo `a % d` matching Zed `#divByZero` semantics. -/
def checkedMod (a d : Int) : TotalResult Int :=
  if d == 0 then .divByZero else .ok (a % d)

/-- Symbolic relational discharge guard for `0 ≤ i < len`. -/
def guardIdxInBounds (i len : Int) : Bool :=
  decide (0 ≤ i ∧ i < len)

/-- Symbolic relational discharge guard for `1 ≤ endIdx ≤ len` (for `xs[endIdx - 1]`). -/
def guardEndSubOneInBounds (endIdx len : Int) : Bool :=
  decide (1 ≤ endIdx ∧ endIdx ≤ len)

/-- Symbolic relational discharge guard for `k in m`. -/
def guardKeyInMap (m : List (Int × Int)) (k : Int) : Bool :=
  mapContains m k

/-- Symbolic relational discharge guard for `d ≠ 0`. -/
def guardDivNonZero (d : Int) : Bool :=
  decide (d ≠ 0)

/-- Length-preserving array transformation step. -/
inductive LenPreservingOp where
  | id
  | set (j : Nat) (v : Int)
  | map (f : Int → Int)

/-- Applies one length-preserving array transformation. -/
def applyLenOp (xs : List Int) : LenPreservingOp → List Int
  | .id => xs
  | .set j v => arraySet xs j v
  | .map f => arrayMap f xs

/-- Applies a sequence of length-preserving array transformations. -/
def applyLenOps (xs : List Int) : List LenPreservingOp → List Int
  | [] => xs
  | op :: rest => applyLenOps (applyLenOp xs op) rest

/-- Unified totality obligation discharged by static relational bounds analysis. -/
inductive RelationalObligation where
  | arrayIdx (xs : List Int) (ops : List LenPreservingOp) (i : Int)
  | arrayEndSubOne (xs : List Int) (ops : List LenPreservingOp) (endIdx : Int)
  | arrayFillIdx (n : Nat) (v : Int) (i : Int)
  | mapKey (m : List (Int × Int)) (k : Int)
  | intDiv (a d : Int)
  | intMod (a d : Int)

/-- Concrete checked evaluation of a `RelationalObligation`. -/
def evalObligation : RelationalObligation → TotalResult Int
  | .arrayIdx xs ops i => checkedArrayGet (applyLenOps xs ops) i
  | .arrayEndSubOne xs ops endIdx => checkedArrayGet (applyLenOps xs ops) (endIdx - 1)
  | .arrayFillIdx n v i => checkedArrayGet (arrayFill n v) i
  | .mapKey m k => mapLookup m k
  | .intDiv a d => checkedDiv a d
  | .intMod a d => checkedMod a d

/-- Computable static relational totality discharge predicate. -/
def dischargeRelational : RelationalObligation → Bool
  | .arrayIdx xs _ i => guardIdxInBounds i xs.length
  | .arrayEndSubOne xs _ endIdx => guardEndSubOneInBounds endIdx xs.length
  | .arrayFillIdx n _ i => guardIdxInBounds i n
  | .mapKey m k => guardKeyInMap m k
  | .intDiv _ d => guardDivNonZero d
  | .intMod _ d => guardDivNonZero d

/-- 1. `0 ≤ i < xs.length` implies `checkedArrayGet xs i` is total (`.ok`). -/
theorem idx_in_bounds_total (xs : List Int) (i : Int)
    (h0 : 0 ≤ i) (hhi : i < xs.length) :
    ∃ v, checkedArrayGet xs i = .ok v := by
  have hnat : i.toNat < xs.length := by omega
  refine ⟨xs[i.toNat], ?_⟩
  simp [checkedArrayGet, h0, hnat]

/-- Soundness of `guardIdxInBounds`: passing the guard guarantees no `#outOfBounds`. -/
theorem guard_idx_in_bounds_sound (xs : List Int) (i : Int)
    (hg : guardIdxInBounds i xs.length = true) :
    (checkedArrayGet xs i).isOk = true := by
  unfold guardIdxInBounds at hg
  simp only [decide_eq_true_eq] at hg
  rcases idx_in_bounds_total xs i hg.1 hg.2 with ⟨v, hv⟩
  rw [hv]
  rfl

/-- 2. `1 ≤ endIdx ≤ len` implies `0 ≤ endIdx - 1 < len`. -/
theorem end_sub_one_in_bounds (endIdx len : Int)
    (hlo : 1 ≤ endIdx) (hhi : endIdx ≤ len) :
    0 ≤ endIdx - 1 ∧ endIdx - 1 < len := by
  omega

/-- `1 ≤ endIdx ≤ xs.length` implies `xs[endIdx - 1]` is total. -/
theorem end_sub_one_total (xs : List Int) (endIdx : Int)
    (hlo : 1 ≤ endIdx) (hhi : endIdx ≤ xs.length) :
    ∃ v, checkedArrayGet xs (endIdx - 1) = .ok v := by
  have hb := end_sub_one_in_bounds endIdx xs.length hlo hhi
  exact idx_in_bounds_total xs (endIdx - 1) hb.1 hb.2

/-- Soundness of `guardEndSubOneInBounds`: passing the guard guarantees `xs[end - 1]` is total. -/
theorem guard_end_sub_one_sound (xs : List Int) (endIdx : Int)
    (hg : guardEndSubOneInBounds endIdx xs.length = true) :
    (checkedArrayGet xs (endIdx - 1)).isOk = true := by
  unfold guardEndSubOneInBounds at hg
  simp only [decide_eq_true_eq] at hg
  rcases end_sub_one_total xs endIdx hg.1 hg.2 with ⟨v, hv⟩
  rw [hv]
  rfl

/-- 3a. `arraySet` preserves array length. -/
theorem array_set_preserves_len (xs : List Int) (j : Nat) (v : Int) :
    (arraySet xs j v).length = xs.length := by
  simp [arraySet]

/-- 3b. `arrayMap` preserves array length. -/
theorem array_map_preserves_len (f : Int → Int) (xs : List Int) :
    (arrayMap f xs).length = xs.length := by
  simp [arrayMap]

/-- 3c. `arrayFill n v` produces exact length `n`. -/
theorem array_fill_exact_len (n : Nat) (v : Int) :
    (arrayFill n v).length = n := by
  simp [arrayFill]

/-- `arraySet` preserves index totality facts. -/
theorem array_set_preserves_totality (xs : List Int) (i : Int) (j : Nat) (v : Int)
    (h0 : 0 ≤ i) (hhi : i < xs.length) :
    ∃ u, checkedArrayGet (arraySet xs j v) i = .ok u := by
  have hlen : (arraySet xs j v).length = xs.length := array_set_preserves_len xs j v
  exact idx_in_bounds_total (arraySet xs j v) i h0 (by omega)

/-- `arrayMap` preserves index totality facts. -/
theorem array_map_preserves_totality (f : Int → Int) (xs : List Int) (i : Int)
    (h0 : 0 ≤ i) (hhi : i < xs.length) :
    ∃ u, checkedArrayGet (arrayMap f xs) i = .ok u := by
  have hlen : (arrayMap f xs).length = xs.length := array_map_preserves_len f xs
  exact idx_in_bounds_total (arrayMap f xs) i h0 (by omega)

/-- `arrayFill n v` makes every `0 ≤ i < n` total. -/
theorem array_fill_idx_total (n : Nat) (v i : Int)
    (h0 : 0 ≤ i) (hhi : i < n) :
    ∃ u, checkedArrayGet (arrayFill n v) i = .ok u := by
  have hlen : (arrayFill n v).length = n := array_fill_exact_len n v
  exact idx_in_bounds_total (arrayFill n v) i h0 (by omega)

/-- Every single `LenPreservingOp` preserves array length. -/
theorem apply_len_op_preserves_len (xs : List Int) (op : LenPreservingOp) :
    (applyLenOp xs op).length = xs.length := by
  cases op with
  | id => rfl
  | set j v => exact array_set_preserves_len xs j v
  | map f => exact array_map_preserves_len f xs

/-- Arbitrary chains of `set`/`map`/`id` preserve array length. -/
theorem len_ops_chain_preserves_len (xs : List Int) (ops : List LenPreservingOp) :
    (applyLenOps xs ops).length = xs.length := by
  induction ops generalizing xs with
  | nil => rfl
  | cons op rest ih =>
    simp only [applyLenOps]
    rw [ih (applyLenOp xs op), apply_len_op_preserves_len xs op]

/-- Chains of length-preserving ops preserve `guardIdxInBounds` totality. -/
theorem len_ops_chain_preserves_totality (xs : List Int) (ops : List LenPreservingOp) (i : Int)
    (hg : guardIdxInBounds i xs.length = true) :
    (checkedArrayGet (applyLenOps xs ops) i).isOk = true := by
  have hlen : (applyLenOps xs ops).length = xs.length := len_ops_chain_preserves_len xs ops
  apply guard_idx_in_bounds_sound
  rw [hlen]
  exact hg

/-- Chains of length-preserving ops preserve `guardEndSubOneInBounds` totality. -/
theorem len_ops_chain_preserves_end_sub_one_totality (xs : List Int)
    (ops : List LenPreservingOp) (endIdx : Int)
    (hg : guardEndSubOneInBounds endIdx xs.length = true) :
    (checkedArrayGet (applyLenOps xs ops) (endIdx - 1)).isOk = true := by
  have hlen : (applyLenOps xs ops).length = xs.length := len_ops_chain_preserves_len xs ops
  apply guard_end_sub_one_sound
  rw [hlen]
  exact hg

/-- 4. `k ∈ m` implies `mapLookup m k` is total (never `#notFound`). -/
theorem map_contains_implies_lookup_total (m : List (Int × Int)) (k : Int)
    (hin : mapContains m k = true) :
    ∃ v, mapLookup m k = .ok v := by
  unfold mapContains at hin
  unfold mapLookup
  cases hf : m.find? (fun p => p.1 == k) with
  | none =>
    rw [hf] at hin
    contradiction
  | some p =>
    exact ⟨p.2, rfl⟩

/-- Soundness of `guardKeyInMap`: passing the guard guarantees no `#notFound`. -/
theorem guard_key_in_map_sound (m : List (Int × Int)) (k : Int)
    (hg : guardKeyInMap m k = true) :
    (mapLookup m k).isOk = true := by
  rcases map_contains_implies_lookup_total m k hg with ⟨v, hv⟩
  rw [hv]
  rfl

/-- `mapInsert` establishes membership for the inserted key and preserves existing keys. -/
theorem map_insert_preserves_contains (m : List (Int × Int)) (k k' v : Int)
    (h : k = k' ∨ mapContains m k = true) :
    mapContains (mapInsert m k' v) k = true := by
  unfold mapContains mapInsert at *
  simp only [List.find?_cons]
  cases h with
  | inl heq =>
    subst heq
    simp
  | inr hin =>
    cases hcmp : (k' == k) with
    | true => simp
    | false => exact hin

/-- `mapInsert` preserves map-lookup totality for the inserted key and all prior keys. -/
theorem map_insert_preserves_lookup_total (m : List (Int × Int)) (k k' v : Int)
    (h : k = k' ∨ mapContains m k = true) :
    (mapLookup (mapInsert m k' v) k).isOk = true := by
  exact guard_key_in_map_sound (mapInsert m k' v) k (map_insert_preserves_contains m k k' v h)

/-- 5a. `d ≠ 0` implies `checkedDiv a d` is total. -/
theorem div_nonzero_total (a d : Int) (hd : d ≠ 0) :
    checkedDiv a d = .ok (a / d) := by
  unfold checkedDiv
  have hbeq : (d == 0) = false := beq_false_of_ne hd
  rw [hbeq]
  rfl

/-- 5b. `d ≠ 0` implies `checkedMod a d` is total. -/
theorem mod_nonzero_total (a d : Int) (hd : d ≠ 0) :
    checkedMod a d = .ok (a % d) := by
  unfold checkedMod
  have hbeq : (d == 0) = false := beq_false_of_ne hd
  rw [hbeq]
  rfl

/-- Soundness of `guardDivNonZero`: both `div` and `mod` succeed without `#divByZero`. -/
theorem guard_div_mod_sound (a d : Int) (hg : guardDivNonZero d = true) :
    (checkedDiv a d).isOk = true ∧ (checkedMod a d).isOk = true := by
  unfold guardDivNonZero at hg
  simp only [decide_eq_true_eq] at hg
  rw [div_nonzero_total a d hg, mod_nonzero_total a d hg]
  exact ⟨rfl, rfl⟩

/-- Master soundness: every obligation accepted by `dischargeRelational` evaluates to `.ok`. -/
theorem discharge_relational_sound (ob : RelationalObligation)
    (hg : dischargeRelational ob = true) :
    (evalObligation ob).isOk = true := by
  cases ob with
  | arrayIdx xs ops i =>
    exact len_ops_chain_preserves_totality xs ops i hg
  | arrayEndSubOne xs ops endIdx =>
    exact len_ops_chain_preserves_end_sub_one_totality xs ops endIdx hg
  | arrayFillIdx n v i =>
    have hlen : (arrayFill n v).length = n := array_fill_exact_len n v
    apply guard_idx_in_bounds_sound
    rw [hlen]
    exact hg
  | mapKey m k =>
    exact guard_key_in_map_sound m k hg
  | intDiv a d =>
    exact (guard_div_mod_sound a d hg).1
  | intMod a d =>
    exact (guard_div_mod_sound a d hg).2

/-- Negative control 1: off-by-one `i = xs.length` faults `#outOfBounds` and fails guard. -/
theorem neg_ctrl_oob_at_len :
    checkedArrayGet [10, 20, 30] 3 = .outOfBounds ∧
    guardIdxInBounds 3 3 = false := by
  decide

/-- Negative control 2: negative index `i = -1` faults `#outOfBounds` and fails guard. -/
theorem neg_ctrl_oob_negative_idx :
    checkedArrayGet [10, 20, 30] (-1) = .outOfBounds ∧
    guardIdxInBounds (-1) 3 = false := by
  decide

/-- Negative control 3: `end = 0` makes `end - 1 = -1` fault `#outOfBounds` and fails guard. -/
theorem neg_ctrl_end_zero_underflow :
    checkedArrayGet [10, 20, 30] (0 - 1) = .outOfBounds ∧
    guardEndSubOneInBounds 0 3 = false := by
  decide

/-- Negative control 4: length-shrinking `dropLast` (`pop`) breaks length invariance. -/
theorem neg_ctrl_pop_breaks_len_invariance :
    let xs : List Int := [10, 20, 30]
    xs.dropLast.length ≠ xs.length ∧
    checkedArrayGet xs.dropLast 2 = .outOfBounds := by
  decide

/-- Negative control 5: absent map key `k ∉ m` faults `#notFound` and fails guard. -/
theorem neg_ctrl_missing_key_not_found :
    mapLookup [(1, 10), (2, 20)] 3 = .notFound ∧
    guardKeyInMap [(1, 10), (2, 20)] 3 = false := by
  decide

/-- Negative control 6: zero divisor `d = 0` faults `#divByZero` on `div` and `mod`. -/
theorem neg_ctrl_div_mod_zero_faults :
    checkedDiv 42 0 = .divByZero ∧
    checkedMod 42 0 = .divByZero ∧
    guardDivNonZero 0 = false := by
  decide

/-! ### Axiom guards (every theorem checked against Lean 4 core axioms only) -/

/-- info: 'ZedVerify.StaticRelationalBoundsTotality.idx_in_bounds_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.idx_in_bounds_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.guard_idx_in_bounds_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.guard_idx_in_bounds_sound
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.end_sub_one_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.end_sub_one_in_bounds
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.end_sub_one_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.end_sub_one_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.guard_end_sub_one_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.guard_end_sub_one_sound
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.array_set_preserves_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.array_set_preserves_len
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.array_map_preserves_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.array_map_preserves_len
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.array_fill_exact_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.array_fill_exact_len
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.array_set_preserves_totality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.array_set_preserves_totality
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.array_map_preserves_totality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.array_map_preserves_totality
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.array_fill_idx_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.array_fill_idx_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.apply_len_op_preserves_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.apply_len_op_preserves_len
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.len_ops_chain_preserves_len' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.len_ops_chain_preserves_len
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.len_ops_chain_preserves_totality' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.len_ops_chain_preserves_totality
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.len_ops_chain_preserves_end_sub_one_totality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.len_ops_chain_preserves_end_sub_one_totality
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.map_contains_implies_lookup_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.map_contains_implies_lookup_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.guard_key_in_map_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.guard_key_in_map_sound
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.map_insert_preserves_contains' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.map_insert_preserves_contains
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.map_insert_preserves_lookup_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.map_insert_preserves_lookup_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.div_nonzero_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.div_nonzero_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.mod_nonzero_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.mod_nonzero_total
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.guard_div_mod_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.guard_div_mod_sound
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.discharge_relational_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.discharge_relational_sound
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_oob_at_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_oob_at_len
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_oob_negative_idx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_oob_negative_idx
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_end_zero_underflow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_end_zero_underflow
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_pop_breaks_len_invariance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_pop_breaks_len_invariance
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_missing_key_not_found' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_missing_key_not_found
/-- info: 'ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_div_mod_zero_faults' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StaticRelationalBoundsTotality.neg_ctrl_div_mod_zero_faults

end ZedVerify.StaticRelationalBoundsTotality
