/-
  ZedVerify.StaticRelBoundsTotalitySound — Zero-trust Lean 4 (`--trust=0`) soundness proofs
  for Zed's static relational bounds and map-membership totality checker (`RelBoundsEnv`):
  (a) Relational bounds `(i >= 0)`, `(i < len(a))`, `(lo <= i <= hi < len(a))`, `a.len > 0`
      guarantee `ArrayGet(a, i)` / `ArraySet(a, i, v)` cannot produce `#outOfBounds`.
  (b) Loop induction strengthening for `for i in 0..a.len` and `while i < a.len` (`i >= 0`,
      monotonic increment) preserves `0 <= i < a.len` across arbitrary iterations.
  (c) Relational `InMap(k, m)` from `if k in m` (true) and `if k not in m` (else) makes `m[k]`
      total for dynamic non-singleton `k : Int` and strictly never bleeds to `k2 != k`.
  (d) Sound invalidation on shadowing/rebinding & mutation (`pop`, `remove(k)`) + negative controls.
-/
namespace ZedVerify.StaticRelBoundsTotalitySound
/-! ## Section 1: Runtime Store, Values, and Fallible Collection Semantics -/
abbrev Var := Nat
abbrev Arr := List Int
abbrev KMap := List (Int × Int)
inductive Val where | int (n : Int) | arr (xs : Arr) | map (es : KMap) deriving Repr, DecidableEq
abbrev Store := Var → Option Val
def updateStore (s : Store) (x : Var) (v : Val) : Store := fun y => if y = x then some v else s y
inductive FailAtom where | outOfBounds | notFound | typeErr deriving Repr, DecidableEq
inductive EvalRes (α : Type) where | ok (v : α) | err (atom : FailAtom) deriving Repr, DecidableEq
def arrayGet (xs : Arr) (idx : Int) : EvalRes Int :=
  if 0 ≤ idx then match xs[idx.toNat]? with | some v => .ok v | none => .err .outOfBounds else .err .outOfBounds
def arraySet (xs : Arr) (idx : Int) (v : Int) : EvalRes Arr :=
  if 0 ≤ idx then if idx.toNat < xs.length then .ok (xs.set idx.toNat v) else .err .outOfBounds else .err .outOfBounds
def arrayPop (xs : Arr) : EvalRes Arr :=
  if xs.length = 0 then .err .outOfBounds else .ok (xs.take (xs.length - 1))
def mapLookup : KMap → Int → Option Int
  | [], _ => none | (k0, v0) :: rest, k => if k0 == k then some v0 else mapLookup rest k
def mapContains (m : KMap) (k : Int) : Bool := (mapLookup m k).isSome
def mapGet (m : KMap) (k : Int) : EvalRes Int := match mapLookup m k with | some v => .ok v | none => .err .notFound
def mapSet (m : KMap) (k v : Int) : KMap := (k, v) :: m
def mapRemove (m : KMap) (k : Int) : KMap := m.filter (fun p => !(p.1 == k))
def evalArrayGet (s : Store) (a i : Var) : EvalRes Int :=
  match s a, s i with | some (.arr xs), some (.int idx) => arrayGet xs idx | _, _ => .err .typeErr
def evalArraySet (s : Store) (a i : Var) (v : Int) : EvalRes Arr :=
  match s a, s i with | some (.arr xs), some (.int idx) => arraySet xs idx v | _, _ => .err .typeErr
def evalMapGet (s : Store) (m k : Var) : EvalRes Int :=
  match s m, s k with | some (.map es), some (.int key) => mapGet es key | _, _ => .err .typeErr
/-- Theorem 1: `0 ≤ idx < xs.length` makes `arrayGet` total (never `#outOfBounds`). -/
theorem arrayGet_total (xs : Arr) (idx : Int) (h0 : 0 ≤ idx) (hlt : idx < (xs.length : Int)) : ∃ (hn : idx.toNat < xs.length), arrayGet xs idx = .ok (xs[idx.toNat]'hn) ∧ arrayGet xs idx ≠ .err .outOfBounds := by
  have hn : idx.toNat < xs.length := by omega
  exact ⟨hn, by simp [arrayGet, h0, List.getElem?_eq_getElem hn], by simp [arrayGet, h0, List.getElem?_eq_getElem hn]⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.arrayGet_total' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.arrayGet_total
/-- Theorem 2: `0 ≤ idx < xs.length` makes `arraySet` total and length-preserving. -/
theorem arraySet_total_len (xs : Arr) (idx : Int) (v : Int) (h0 : 0 ≤ idx) (hlt : idx < (xs.length : Int)) : arraySet xs idx v = .ok (xs.set idx.toNat v) ∧ (xs.set idx.toNat v).length = xs.length ∧ arraySet xs idx v ≠ .err .outOfBounds := by
  have hn : idx.toNat < xs.length := by omega
  exact ⟨by simp [arraySet, h0, hn], List.length_set, by simp [arraySet, h0, hn]⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.arraySet_total_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.arraySet_total_len
/-! ## Section 2: `RelBoundsEnv` Relational Facts & Transitive Bounds Deduction (Pillar a) -/
inductive RelFact where
  | nonNeg (x : Var) | ltLen (i a : Var) | leVar (x y : Var)
  | lenPos (a : Var) | eqZero (x : Var) | inMap (k m : Var) deriving Repr, DecidableEq
abbrev RelBoundsEnv := List RelFact
def FactHolds (f : RelFact) (s : Store) : Prop :=
  match f with
  | .nonNeg x => ∃ n, s x = some (.int n) ∧ 0 ≤ n
  | .ltLen i a => ∃ n xs, s i = some (.int n) ∧ s a = some (.arr xs) ∧ n < (xs.length : Int)
  | .leVar x y => ∃ nx ny, s x = some (.int nx) ∧ s y = some (.int ny) ∧ nx ≤ ny
  | .lenPos a => ∃ xs, s a = some (.arr xs) ∧ 0 < xs.length
  | .eqZero x => s x = some (.int 0)
  | .inMap k m => ∃ key es, s k = some (.int key) ∧ s m = some (.map es) ∧ mapContains es key = true
def EnvSound (env : RelBoundsEnv) (s : Store) : Prop := ∀ f, f ∈ env → FactHolds f s
def provesNonNeg0 (env : RelBoundsEnv) (i : Var) : Bool := env.any (fun f => f == .nonNeg i || f == .eqZero i)
def provesNonNegFuel : Nat → RelBoundsEnv → Var → Bool
  | 0, env, i => provesNonNeg0 env i
  | fuel + 1, env, i =>
      provesNonNeg0 env i ||
      env.any (fun f => match f with | .leVar lo hi => hi == i && provesNonNegFuel fuel env lo | _ => false)
def provesLtLen0 (env : RelBoundsEnv) (i a : Var) : Bool :=
  env.any (fun f => f == .ltLen i a) || (env.any (fun f => f == .eqZero i) && env.any (fun f => f == .lenPos a))
def provesLtLenFuel : Nat → RelBoundsEnv → Var → Var → Bool
  | 0, env, i, a => provesLtLen0 env i a
  | fuel + 1, env, i, a =>
      provesLtLen0 env i a ||
      env.any (fun f => match f with | .leVar lo hi => lo == i && provesLtLenFuel fuel env hi a | _ => false)
def provesNonNeg (env : RelBoundsEnv) (i : Var) : Bool := provesNonNegFuel env.length env i
def provesLtLen (env : RelBoundsEnv) (i a : Var) : Bool := provesLtLenFuel env.length env i a
def provesInBounds (env : RelBoundsEnv) (a i : Var) : Bool := provesNonNeg env i && provesLtLen env i a
def provesLenPos (env : RelBoundsEnv) (a : Var) : Bool := env.any (fun f => f == .lenPos a)
def provesInMap (env : RelBoundsEnv) (k m : Var) : Bool := env.any (fun f => f == .inMap k m)
/-- Theorem 3: Transitive lower-bound soundness (`nonNeg`, `eqZero`, and `lo ≤ ... ≤ i`). -/
theorem nonNeg_sound (fuel : Nat) (env : RelBoundsEnv) (s : Store) (i : Var) (hs : EnvSound env s) (hp : provesNonNegFuel fuel env i = true) : ∃ n, s i = some (.int n) ∧ 0 ≤ n := by
  have hB : ∀ j, provesNonNeg0 env j = true → ∃ n, s j = some (.int n) ∧ 0 ≤ n := fun j h0 => by
    obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp h0; rcases Bool.or_eq_true_iff.mp hE with h1 | h2
    · have h : f = .nonNeg j := beq_iff_eq.mp h1; subst h; exact hs _ hf
    · have h : f = .eqZero j := beq_iff_eq.mp h2; subst h; exact ⟨0, hs _ hf, by omega⟩
  induction fuel generalizing i with
  | zero => exact hB i hp
  | succ _ ih =>
      simp only [provesNonNegFuel] at hp; rcases Bool.or_eq_true_iff.mp hp with h0 | hst
      · exact hB i h0
      · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hst; cases f with
        | leVar lo hi =>
            obtain ⟨hE, hlo⟩ := Bool.and_eq_true_iff.mp hm; have hhi : hi = i := beq_iff_eq.mp hE; subst hhi
            obtain ⟨nlo, ni, hsl, hsi, hle⟩ := hs (.leVar lo hi) hf; obtain ⟨nlo', hsl', hnn⟩ := ih lo hlo
            rw [hsl] at hsl'; injection hsl' with hv; injection hv with hn; exact ⟨ni, hsi, by omega⟩
        | nonNeg _ | ltLen _ _ | lenPos _ | eqZero _ | inMap _ _ => cases hm
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.nonNeg_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.nonNeg_sound
/-- Theorem 4: Transitive upper-bound soundness (`ltLen`, `eqZero + lenPos`, `i ≤ ... ≤ hi < len(a)`). -/
theorem ltLen_sound (fuel : Nat) (env : RelBoundsEnv) (s : Store) (i a : Var) (hs : EnvSound env s) (hp : provesLtLenFuel fuel env i a = true) : ∃ n xs, s i = some (.int n) ∧ s a = some (.arr xs) ∧ n < (xs.length : Int) := by
  have hB : ∀ j, provesLtLen0 env j a = true → ∃ n xs, s j = some (.int n) ∧ s a = some (.arr xs) ∧ n < (xs.length : Int) := fun j h0 => by
    rcases Bool.or_eq_true_iff.mp h0 with hlt | hzp
    · obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp hlt; have h : f = .ltLen j a := beq_iff_eq.mp hE; subst h; exact hs _ hf
    · obtain ⟨hz, hpL⟩ := Bool.and_eq_true_iff.mp hzp
      obtain ⟨f1, hf1, he1⟩ := List.any_eq_true.mp hz; obtain ⟨f2, hf2, he2⟩ := List.any_eq_true.mp hpL
      have h1 : f1 = .eqZero j := beq_iff_eq.mp he1; subst h1; have h2 : f2 = .lenPos a := beq_iff_eq.mp he2; subst h2
      obtain ⟨xs, hsa, hpos⟩ := hs (.lenPos a) hf2; exact ⟨0, xs, hs (.eqZero j) hf1, hsa, by omega⟩
  induction fuel generalizing i with
  | zero => exact hB i hp
  | succ _ ih =>
      simp only [provesLtLenFuel] at hp; rcases Bool.or_eq_true_iff.mp hp with h0 | hst
      · exact hB i h0
      · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hst; cases f with
        | leVar lo hi =>
            obtain ⟨hE, hhi⟩ := Bool.and_eq_true_iff.mp hm; have hlo : lo = i := beq_iff_eq.mp hE; subst hlo
            obtain ⟨nlo, nhi, hsl, hsh, hle⟩ := hs (.leVar lo hi) hf; obtain ⟨nhi', xs, hsh', hsa, hlt⟩ := ih hi hhi
            rw [hsh] at hsh'; injection hsh' with hv; injection hv with hn; exact ⟨nlo, xs, hsl, hsa, by omega⟩
        | nonNeg _ | ltLen _ _ | lenPos _ | eqZero _ | inMap _ _ => cases hm
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.ltLen_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.ltLen_sound
/-- Theorem 5 (Pillar a): Static `provesInBounds env a i` guarantees `ArrayGet` & `ArraySet` totality. -/
theorem inBounds_ops_total (env : RelBoundsEnv) (s : Store) (a i : Var) (hs : EnvSound env s) (hb : provesInBounds env a i = true) : (∃ v, evalArrayGet s a i = .ok v) ∧ evalArrayGet s a i ≠ .err .outOfBounds ∧ (∀ val, (∃ xs', evalArraySet s a i val = .ok xs') ∧ evalArraySet s a i val ≠ .err .outOfBounds) := by
  obtain ⟨hnn, hlt⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨n1, hsi1, hge0⟩ := nonNeg_sound env.length env s i hs hnn
  obtain ⟨n2, xs, hsi2, hsa, hltLen⟩ := ltLen_sound env.length env s i a hs hlt
  rw [hsi1] at hsi2; injection hsi2 with hv; injection hv with hn; subst hn
  obtain ⟨hn, hgetOk, hgetNe⟩ := arrayGet_total xs n1 hge0 hltLen
  refine ⟨⟨xs[n1.toNat]'hn, by simp [evalArrayGet, hsa, hsi1, hgetOk]⟩, by simp [evalArrayGet, hsa, hsi1, hgetNe], fun val => ?_⟩
  obtain ⟨hsetOk, _, hsetNe⟩ := arraySet_total_len xs n1 val hge0 hltLen
  exact ⟨⟨xs.set n1.toNat val, by simp [evalArraySet, hsa, hsi1, hsetOk]⟩, by simp [evalArraySet, hsa, hsi1, hsetNe]⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.inBounds_ops_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.inBounds_ops_total
/-- Theorem 6 (Pillar a): `(0 ≤ lo ≤ i ≤ hi < len(a))` and `a.len > 0` discharge `#outOfBounds`. -/
theorem interval_pos_total (s : Store) (a lo i hi : Var) : (EnvSound [.nonNeg lo, .leVar lo i, .leVar i hi, .ltLen hi a] s → provesInBounds [.nonNeg lo, .leVar lo i, .leVar i hi, .ltLen hi a] a i = true ∧ evalArrayGet s a i ≠ .err .outOfBounds ∧ ∀ val, evalArraySet s a i val ≠ .err .outOfBounds) ∧ (EnvSound [.lenPos a] s → provesLenPos [.lenPos a] a = true ∧ ∃ xs, s a = some (.arr xs) ∧ arrayGet xs 0 ≠ .err .outOfBounds ∧ ∀ val, arraySet xs 0 val ≠ .err .outOfBounds) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · have hb : provesInBounds [.nonNeg lo, .leVar lo i, .leVar i hi, .ltLen hi a] a i = true := by
      simp [provesInBounds, provesNonNeg, provesNonNegFuel, provesNonNeg0, provesLtLen, provesLtLenFuel, provesLtLen0]
    have htot := inBounds_ops_total _ s a i hs hb; exact ⟨hb, htot.2.1, fun val => (htot.2.2 val).2⟩
  · obtain ⟨xs, hsa, hpos⟩ := hs (.lenPos a) (List.mem_cons_self ..)
    exact ⟨by simp [provesLenPos], xs, hsa, (arrayGet_total xs 0 (by omega) (by omega)).2.2,
      fun val => (arraySet_total_len xs 0 val (by omega) (by omega)).2.2⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.interval_pos_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.interval_pos_total
/-! ## Section 3: Branch Narrowing & Relational `InMap(k, m)` Totality (Pillar c) -/
def evalFact (s : Store) : RelFact → Option Bool
  | .nonNeg x => match s x with | some (.int n) => some (decide (0 ≤ n)) | _ => none
  | .ltLen i a => match s i, s a with | some (.int n), some (.arr xs) => some (decide (n < (xs.length : Int))) | _, _ => none
  | .leVar x y => match s x, s y with | some (.int nx), some (.int ny) => some (decide (nx ≤ ny)) | _, _ => none
  | .lenPos a => match s a with | some (.arr xs) => some (decide (0 < xs.length)) | _ => none
  | .eqZero x => match s x with | some (.int n) => some (decide (n = 0)) | _ => none
  | .inMap k m => match s k, s m with | some (.int key), some (.map es) => some (mapContains es key) | _, _ => none
inductive Cond where | fact (f : RelFact) | notInMap (k m : Var) | and (c1 c2 : Cond) | not (c : Cond) deriving Repr, DecidableEq
def evalCond (s : Store) : Cond → Option Bool
  | .fact f => evalFact s f
  | .notInMap k m => match evalFact s (.inMap k m) with | some b => some (!b) | none => none
  | .and c1 c2 => match evalCond s c1, evalCond s c2 with | some b1, some b2 => some (b1 && b2) | _, _ => none
  | .not c => match evalCond s c with | some b => some (!b) | none => none
def narrowCond (env : RelBoundsEnv) (c : Cond) (branch : Bool) : RelBoundsEnv :=
  match c, branch with
  | .fact f, true => f :: env | .notInMap k m, false => .inMap k m :: env
  | .and c1 c2, true => narrowCond (narrowCond env c1 true) c2 true | .not c1, b => narrowCond env c1 (!b) | _, _ => env
/-- Theorem 7: Branch narrowing `narrowCond` is sound for all relational & map guards. -/
theorem narrowCond_sound (env : RelBoundsEnv) (s : Store) (c : Cond) (b : Bool) (hs : EnvSound env s) (hc : evalCond s c = some b) : EnvSound (narrowCond env c b) s := by
  have hF : ∀ f, evalFact s f = some true → FactHolds f s := fun f h => by
    cases f <;> simp only [evalFact] at h <;> split at h <;> first | cases h |
      (simp only [Option.some.injEq, decide_eq_true_eq] at h; first | exact ⟨_, ‹_›, h⟩ | exact ⟨_, _, ‹_›, ‹_›, h⟩ | (subst h; exact ‹_›))
  induction c generalizing env b with
  | fact f =>
      cases b; (· exact hs)
      intro g hg; rcases List.mem_cons.mp hg with rfl | ht; (· exact hF g hc); (· exact hs g ht)
  | notInMap k m =>
      cases b
      · intro g hg; rcases List.mem_cons.mp hg with rfl | ht; (· unfold evalCond at hc; cases hf : evalFact s (.inMap k m) with
          | none => simp [hf] at hc | some _ => simp only [hf, Option.some.injEq, Bool.not_eq_false'] at hc; exact hF (.inMap k m) (hc ▸ hf))
        exact hs g ht
      · exact hs
  | and c1 c2 ih1 ih2 =>
      cases b; (· exact hs)
      unfold evalCond at hc; cases h1 : evalCond s c1 <;> cases h2 : evalCond s c2 <;> simp only [h1, h2] at hc
      · cases hc
      · cases hc
      · cases hc
      · simp only [Option.some.injEq, Bool.and_eq_true] at hc
        exact ih2 (narrowCond env c1 true) true (ih1 env true hs (hc.1 ▸ h1)) (hc.2 ▸ h2)
  | not c1 ih =>
      unfold evalCond at hc; cases h1 : evalCond s c1 <;> simp only [h1] at hc
      · cases hc
      · simp only [Option.some.injEq] at hc; rename_i b1
        exact ih env (!b) hs ((by cases b1 <;> cases b <;> simp at hc ⊢ : b1 = !b) ▸ h1)
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.narrowCond_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.narrowCond_sound
/-- Theorem 8 (Pillar c): `InMap(k, m)` (`if k in m` true / `if k not in m` else) makes `m[k]` total for any dynamic `k : Int`. -/
theorem inMap_branch_total (env : RelBoundsEnv) (s : Store) (k m : Var) (hs : EnvSound env s) : (provesInMap env k m = true → (∃ v, evalMapGet s m k = .ok v) ∧ evalMapGet s m k ≠ .err .notFound) ∧ (evalCond s (.fact (.inMap k m)) = some true → let eT := narrowCond env (.fact (.inMap k m)) true
      EnvSound eT s ∧ provesInMap eT k m = true ∧ (∃ v, evalMapGet s m k = .ok v) ∧ evalMapGet s m k ≠ .err .notFound) ∧
    (evalCond s (.notInMap k m) = some false →
      let eE := narrowCond env (.notInMap k m) false
      EnvSound eE s ∧ provesInMap eE k m = true ∧ (∃ v, evalMapGet s m k = .ok v) ∧ evalMapGet s m k ≠ .err .notFound) := by
  have hB : ∀ e, EnvSound e s → provesInMap e k m = true → (∃ v, evalMapGet s m k = .ok v) ∧ evalMapGet s m k ≠ .err .notFound :=
    fun e hse hpm => by
      obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp hpm; have hfi : f = .inMap k m := beq_iff_eq.mp hE; subst hfi
      obtain ⟨key, es, hsk, hsm, hmc⟩ := hse _ hf; unfold mapContains at hmc
      cases hlu : mapLookup es key with
      | none => simp [hlu] at hmc
      | some v => exact ⟨⟨v, by simp [evalMapGet, hsm, hsk, mapGet, hlu]⟩, by simp [evalMapGet, hsm, hsk, mapGet, hlu]⟩
  refine ⟨hB env hs, fun hc => ?_, fun hc => ?_⟩
  · have hsT := narrowCond_sound env s (.fact (.inMap k m)) true hs hc
    have hpT : provesInMap (narrowCond env (.fact (.inMap k m)) true) k m = true := by simp [narrowCond, provesInMap]
    exact ⟨hsT, hpT, (hB _ hsT hpT).1, (hB _ hsT hpT).2⟩
  · have hsE := narrowCond_sound env s (.notInMap k m) false hs hc
    have hpE : provesInMap (narrowCond env (.notInMap k m) false) k m = true := by simp [narrowCond, provesInMap]
    exact ⟨hsE, hpE, (hB _ hsE hpE).1, (hB _ hsE hpE).2⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.inMap_branch_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.inMap_branch_total
/-- Theorem 9 (Pillar c): Strict non-bleed — `if k in m` (true) / `if k not in m` (else) never prove `InMap(k2, m)` for `k2 ≠ k`. -/
theorem inMap_strict_isol (env : RelBoundsEnv) (k k2 m m2 : Var) : (provesInMap (narrowCond env (.fact (.inMap k m)) true) k2 m2 = true ↔ (k2 = k ∧ m2 = m) ∨ provesInMap env k2 m2 = true) ∧ (provesInMap (narrowCond env (.notInMap k m) false) k2 m2 = true ↔ (k2 = k ∧ m2 = m) ∨ provesInMap env k2 m2 = true) ∧ narrowCond env (.fact (.inMap k m)) false = env ∧ narrowCond env (.notInMap k m) true = env ∧ (k2 ≠ k → provesInMap env k2 m = false → provesInMap (narrowCond env (.fact (.inMap k m)) true) k2 m = false ∧ provesInMap (narrowCond env (.notInMap k m) false) k2 m = false) := by
  have hiff : ∀ m', provesInMap (.inMap k m :: env) k2 m' = true ↔ (k2 = k ∧ m' = m) ∨ provesInMap env k2 m' = true := fun m' => by
    simp only [provesInMap, List.any_cons, Bool.or_eq_true, beq_iff_eq, RelFact.inMap.injEq]
    exact ⟨fun h => h.elim (fun ⟨hk, hm⟩ => Or.inl ⟨hk.symm, hm.symm⟩) Or.inr, fun h => h.elim (fun ⟨hk, hm⟩ => Or.inl ⟨hk.symm, hm.symm⟩) Or.inr⟩
  refine ⟨hiff m2, hiff m2, rfl, rfl, fun hne hprev => ?_⟩
  have hf : provesInMap (.inMap k m :: env) k2 m = false := Bool.eq_false_iff.mpr fun ht => by
    rcases (hiff m).mp ht with ⟨heq, _⟩ | h0; (· exact hne heq); (· rw [hprev] at h0; cases h0)
  exact ⟨hf, hf⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.inMap_strict_isol' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.inMap_strict_isol
/-! ## Section 4: Invalidation on Shadowing/Rebinding & Collection Mutation (Pillar d) -/
def factMentions (f : RelFact) (v : Var) : Bool :=
  match f with
  | .nonNeg x => x == v | .ltLen i a => i == v || a == v | .leVar x y => x == v || y == v
  | .lenPos a => a == v | .eqZero x => x == v | .inMap k m => k == v || m == v
def invalidateVar (env : RelBoundsEnv) (v : Var) : RelBoundsEnv := env.filter (fun f => !factMentions f v)
def onRebind (env : RelBoundsEnv) (x : Var) : RelBoundsEnv := invalidateVar env x
def onArrayPop (env : RelBoundsEnv) (a : Var) : RelBoundsEnv := invalidateVar env a
def onArraySet (env : RelBoundsEnv) (_a : Var) : RelBoundsEnv := env
def onMapRemove (env : RelBoundsEnv) (m : Var) : RelBoundsEnv := invalidateVar env m
def onMapSet (env : RelBoundsEnv) (k m : Var) : RelBoundsEnv := if k == m then invalidateVar env m else .inMap k m :: env
/-- Theorem 10 (Pillar d): Rebinding/shadowing `x` preserves `EnvSound` after `invalidateVar`. -/
theorem invalidate_sound (env : RelBoundsEnv) (s : Store) (x : Var) (v : Val) (hs : EnvSound env s) : EnvSound (invalidateVar env x) (updateStore s x v) := by
  intro f hf; obtain ⟨hmem, hnotm⟩ := List.mem_filter.mp hf; have hO := hs f hmem
  have hNe : ∀ y, factMentions f y = true → updateStore s x v y = s y := fun y hy => ite_eq_right (fun heq => by subst heq; simp [hy] at hnotm)
  cases f <;> simp only [FactHolds] at hO ⊢ <;> (try rw [hNe _ (by simp [factMentions])]) <;> (try rw [hNe _ (by simp [factMentions])]) <;> exact hO
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.invalidate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.invalidate_sound
/-- Theorem 11 (Pillar d): `invalidateVar` immediately clears all facts & queries mentioning `x`. -/
theorem invalidate_clears (env : RelBoundsEnv) (a i k m x : Var) : (∀ f, factMentions f x = true → f ∉ invalidateVar env x) ∧ provesNonNeg (invalidateVar env i) i = false ∧ provesInBounds (invalidateVar env i) a i = false ∧ provesLtLen (invalidateVar env a) i a = false ∧ provesInBounds (invalidateVar env a) a i = false ∧ provesInMap (invalidateVar env k) k m = false ∧ provesInMap (invalidateVar env m) k m = false := by
  have hNo : ∀ v f, factMentions f v = true → f ∉ invalidateVar env v := fun v f hfm hm => by have h := (List.mem_filter.mp hm).2; simp [hfm] at h
  have hNNZ : provesNonNeg0 (invalidateVar env i) i = false := Bool.eq_false_iff.mpr fun ht => by
    obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp ht; rcases Bool.or_eq_true_iff.mp hE with h1 | h2
    · exact hNo i f (by rw [(beq_iff_eq.mp h1 : f = .nonNeg i)]; simp [factMentions]) hf
    · exact hNo i f (by rw [(beq_iff_eq.mp h2 : f = .eqZero i)]; simp [factMentions]) hf
  have hNN : ∀ fuel, provesNonNegFuel fuel (invalidateVar env i) i = false
    | 0 => hNNZ
    | _ + 1 => Bool.eq_false_iff.mpr fun ht => by
        simp only [provesNonNegFuel, hNNZ, Bool.false_or] at ht; obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp ht
        cases f with
        | leVar lo hi => exact hNo i (.leVar lo hi) (by simp [factMentions, (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hm).1 : hi = i)]) hf
        | nonNeg _ | ltLen _ _ | lenPos _ | eqZero _ | inMap _ _ => cases hm
  have hLtZ : ∀ j, provesLtLen0 (invalidateVar env a) j a = false := fun j => Bool.eq_false_iff.mpr fun ht => by
    rcases Bool.or_eq_true_iff.mp ht with h1 | h2
    · obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp h1; exact hNo a f (by rw [(beq_iff_eq.mp hE : f = .ltLen j a)]; simp [factMentions]) hf
    · obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h2).2; exact hNo a f (by rw [(beq_iff_eq.mp hE : f = .lenPos a)]; simp [factMentions]) hf
  have hLt : ∀ fuel j, provesLtLenFuel fuel (invalidateVar env a) j a = false := fun fuel => by
    induction fuel with
    | zero => exact hLtZ
    | succ _ ih =>
        intro j; exact Bool.eq_false_iff.mpr fun ht => by
          simp only [provesLtLenFuel, hLtZ j, Bool.false_or] at ht; obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp ht
          cases f with | leVar _ hi => have hr := (Bool.and_eq_true_iff.mp hm).2; rw [ih hi] at hr; cases hr | _ => cases hm
  have hMC : ∀ v, (v = k ∨ v = m) → provesInMap (invalidateVar env v) k m = false := fun v hv => Bool.eq_false_iff.mpr fun ht => by
    obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp ht; have hfi : f = .inMap k m := beq_iff_eq.mp hE; subst hfi
    rcases hv with rfl | rfl; (· exact hNo v (.inMap v m) (by simp [factMentions]) hf); (· exact hNo v (.inMap k v) (by simp [factMentions]) hf)
  exact ⟨hNo x, hNN _, by simp [provesInBounds, provesNonNeg, hNN], hLt _ i, by simp [provesInBounds, provesLtLen, hLt], hMC k (Or.inl rfl), hMC m (Or.inr rfl)⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.invalidate_clears' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.invalidate_clears
/-- Theorem 12 (Pillar d): Soundness of `onArrayPop`, `onArraySet`, `onMapRemove`, and `onMapSet`. -/
theorem coll_mut_sound (env : RelBoundsEnv) (s : Store) (hs : EnvSound env s) : (∀ a xs xs', s a = some (.arr xs) → arrayPop xs = .ok xs' → EnvSound (onArrayPop env a) (updateStore s a (.arr xs')) ∧ ∀ i, provesInBounds (onArrayPop env a) a i = false) ∧ (∀ a xs idx val xs', s a = some (.arr xs) → arraySet xs idx val = .ok xs' → EnvSound (onArraySet env a) (updateStore s a (.arr xs'))) ∧ (∀ m es key, s m = some (.map es) → EnvSound (onMapRemove env m) (updateStore s m (.map (mapRemove es key))) ∧ ∀ k, provesInMap (onMapRemove env m) k m = false) ∧ (∀ k m es key val, s m = some (.map es) → s k = some (.int key) → EnvSound (onMapSet env k m) (updateStore s m (.map (mapSet es key val))) ∧ provesInMap (onMapSet env k m) k m = true) := by
  have hMono : ∀ (s1 s2 : Store), (∀ v n, s1 v = some (.int n) → s2 v = some (.int n)) →
      (∀ v xs, s1 v = some (.arr xs) → ∃ xs', s2 v = some (.arr xs') ∧ xs'.length = xs.length) →
      (∀ v es k, s1 v = some (.map es) → mapContains es k = true → ∃ es', s2 v = some (.map es') ∧ mapContains es' k = true) →
      ∀ f, FactHolds f s1 → FactHolds f s2 := fun _ _ hI hA hM f hf => by
    cases f with
    | nonNeg x => obtain ⟨n, hx, h0⟩ := hf; exact ⟨n, hI x n hx, h0⟩
    | ltLen i a => obtain ⟨n, xs, hi, ha, hlt⟩ := hf; obtain ⟨xs', ha', hl⟩ := hA a xs ha; exact ⟨n, xs', hI i n hi, ha', hl.symm ▸ hlt⟩
    | leVar x y => obtain ⟨nx, ny, hx, hy, hle⟩ := hf; exact ⟨nx, ny, hI x nx hx, hI y ny hy, hle⟩
    | lenPos a => obtain ⟨xs, ha, hp⟩ := hf; obtain ⟨xs', ha', hl⟩ := hA a xs ha; exact ⟨xs', ha', hl.symm ▸ hp⟩
    | eqZero x => exact hI x 0 hf
    | inMap k m => obtain ⟨key, es, hk, hm, hc⟩ := hf; obtain ⟨es', hm', hc'⟩ := hM m es key hm hc; exact ⟨key, es', hI k key hk, hm', hc'⟩
  refine ⟨fun a _ xs' _ _ => ⟨invalidate_sound env s a (.arr xs') hs, fun i => (invalidate_clears env a i 0 0 0).2.2.2.2.1⟩,
    fun a xs idx val xs' hsa hset => ?_,
    fun m es key _ => ⟨invalidate_sound env s m (.map (mapRemove es key)) hs, fun k => (invalidate_clears env 0 0 k m 0).2.2.2.2.2.2⟩,
    fun k m es key val hsm hsk => ?_⟩
  · have hlen : xs'.length = xs.length := by
      unfold arraySet at hset; split at hset
      · split at hset; (· injection hset with heq; subst heq; exact List.length_set); (· cases hset)
      · cases hset
    intro f hf; refine hMono s (updateStore s a (.arr xs'))
      (fun v n hv => (ite_eq_right (fun h => by rw [h, hsa] at hv; cases hv)).trans hv)
      (fun v ys hv => Decidable.byCases (p := v = a)
        (fun h => by subst h; rw [hsa] at hv; injection hv with h1; injection h1 with h2; subst h2; exact ⟨xs', ite_eq_left rfl, hlen⟩)
        (fun h => ⟨ys, (ite_eq_right h).trans hv, rfl⟩))
      (fun v es k hv hc => ⟨es, (ite_eq_right (fun h => by rw [h, hsa] at hv; cases hv)).trans hv, hc⟩) f (hs f hf)
  · have hkm : k ≠ m := fun h => by rw [h, hsm] at hsk; cases hsk
    rw [show onMapSet env k m = .inMap k m :: env by simp [onMapSet, hkm]]; refine ⟨fun f hf => ?_, by simp [provesInMap]⟩
    rcases List.mem_cons.mp hf with rfl | htail
    · exact ⟨key, mapSet es key val, (ite_eq_right hkm).trans hsk, ite_eq_left rfl, by simp [mapContains, mapSet, mapLookup]⟩
    · refine hMono s (updateStore s m (.map (mapSet es key val)))
        (fun v n hv => (ite_eq_right (fun h => by rw [h, hsm] at hv; cases hv)).trans hv)
        (fun v ys hv => ⟨ys, (ite_eq_right (fun h => by rw [h, hsm] at hv; cases hv)).trans hv, rfl⟩)
        (fun v es2 k2 hv hc => Decidable.byCases (p := v = m)
          (fun h => by
            subst h; rw [hsm] at hv; injection hv with h1; injection h1 with h2; subst h2
            refine ⟨mapSet es key val, ite_eq_left rfl, ?_⟩
            unfold mapContains mapSet mapLookup; cases (key == k2) with | false => exact hc | true => rfl)
          (fun h => ⟨es2, (ite_eq_right h).trans hv, hc⟩)) f (hs f htail)
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.coll_mut_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.coll_mut_sound
/-! ## Section 5: Loop Induction Strengthening (`for 0..a.len` & `while i < a.len`, Pillar b) -/
def whileBodyEnv (env : RelBoundsEnv) (i a : Var) : RelBoundsEnv := narrowCond env (.fact (.ltLen i a)) true
def forRangeInitEnv (env : RelBoundsEnv) (i : Var) : RelBoundsEnv := .nonNeg i :: invalidateVar env i
def forRangeBodyEnv (env : RelBoundsEnv) (i a : Var) : RelBoundsEnv := whileBodyEnv (forRangeInitEnv env i) i a
def whileIterStep (a i : Var) (valFn stepFn : Int → Int) (s : Store) : EvalRes (Option Store) :=
  match evalCond s (.fact (.ltLen i a)) with
  | some false => .ok none | none => .err .typeErr
  | some true =>
      match evalArrayGet s a i with
      | .err e => .err e
      | .ok v => match evalArraySet s a i (valFn v) with
        | .err e => .err e
        | .ok xs' => match updateStore s a (.arr xs') i with
          | some (.int cur) => .ok (some (updateStore (updateStore s a (.arr xs')) i (.int (stepFn cur))))
          | _ => .err .typeErr
def execWhile (a i : Var) (valFn stepFn : Int → Int) : Nat → Store → EvalRes Store
  | 0, s => .ok s
  | fuel + 1, s => match whileIterStep a i valFn stepFn s with
    | .err e => .err e | .ok none => .ok s | .ok (some s') => execWhile a i valFn stepFn fuel s'
/-- Theorem 13 (Pillar b): Single-step `while i < a.len` proves `0 ≤ i < a.len` & preserves `0 ≤ i'`, `len(a') = len(a)`. -/
theorem while_step_sound (env : RelBoundsEnv) (s : Store) (a i : Var) (xs : Arr) (valFn stepFn : Int → Int) (hNe : i ≠ a) (hs : EnvSound env s) (hnn : provesNonNeg env i = true) (hsa : s a = some (.arr xs)) (hMono : ∀ n, 0 ≤ n → n ≤ stepFn n) (hG : evalCond s (.fact (.ltLen i a)) = some true) : EnvSound (whileBodyEnv env i a) s ∧ provesInBounds (whileBodyEnv env i a) a i = true ∧ ∃ cur xs' s', s i = some (.int cur) ∧ 0 ≤ cur ∧ cur < (xs.length : Int) ∧ whileIterStep a i valFn stepFn s = .ok (some s') ∧ s' i = some (.int (stepFn cur)) ∧ 0 ≤ stepFn cur ∧ s' a = some (.arr xs') ∧ xs'.length = xs.length ∧ EnvSound [.nonNeg i] s' := by
  have hM : ∀ fuel j, provesNonNegFuel fuel env j = true → provesNonNegFuel (fuel + 1) (.ltLen i a :: env) j = true := fun fuel => by
    induction fuel with
    | zero => intro j hp; obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp hp; exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨f, List.mem_cons_of_mem _ hf, hE⟩))
    | succ _ ih =>
        intro j hp; simp only [provesNonNegFuel] at hp; rcases Bool.or_eq_true_iff.mp hp with h0 | hst
        · obtain ⟨f, hf, hE⟩ := List.any_eq_true.mp h0; exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨f, List.mem_cons_of_mem _ hf, hE⟩))
        · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hst; cases f with
          | leVar lo hi => obtain ⟨hE, hlo⟩ := Bool.and_eq_true_iff.mp hm; exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨.leVar lo hi, List.mem_cons_of_mem _ hf, Bool.and_eq_true_iff.mpr ⟨hE, ih lo hlo⟩⟩))
          | _ => cases hm
  have hsB := narrowCond_sound env s (.fact (.ltLen i a)) true hs hG
  have hbB : provesInBounds (whileBodyEnv env i a) a i = true := by
    have hnn' : provesNonNeg (.ltLen i a :: env) i = true := hM env.length i hnn
    simp [whileBodyEnv, narrowCond, provesInBounds, hnn', provesLtLen, provesLtLenFuel, provesLtLen0]
  obtain ⟨cur, hsi, hge0⟩ := nonNeg_sound env.length env s i hs hnn
  have hlt : cur < (xs.length : Int) := by simpa [evalCond, evalFact, hsi, hsa] using hG
  obtain ⟨hn, hgetOk, _⟩ := arrayGet_total xs cur hge0 hlt
  obtain ⟨hsetOk, hsetLen, _⟩ := arraySet_total_len xs cur (valFn (xs[cur.toNat]'hn)) hge0 hlt
  let xs' := xs.set cur.toNat (valFn (xs[cur.toNat]'hn)); let s1 := updateStore s a (.arr xs'); let s' := updateStore s1 i (.int (stepFn cur))
  have hs1i : s1 i = some (.int cur) := (ite_eq_right hNe).trans hsi
  have hge' : 0 ≤ stepFn cur := Int.le_trans hge0 (hMono cur hge0)
  refine ⟨hsB, hbB, cur, xs', s', hsi, hge0, hlt,
    by simp [whileIterStep, hG, evalArrayGet, evalArraySet, hsa, hsi, hgetOk, hsetOk, s', s1, hs1i, xs'],
    ite_eq_left rfl, hge', (ite_eq_right hNe.symm).trans (ite_eq_left rfl), hsetLen, fun f hf => ?_⟩
  rcases List.mem_cons.mp hf with rfl | hnil; (· exact ⟨stepFn cur, ite_eq_left rfl, hge'⟩); (· cases hnil)
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.while_step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.while_step_sound
/-- Theorem 14 (Pillar b): Multi-step `while i < a.len` induction never yields `#outOfBounds` for any `fuel`. -/
theorem while_mono_no_oob (a i : Var) (valFn stepFn : Int → Int) (hNe : i ≠ a) (hMono : ∀ n, 0 ≤ n → n ≤ stepFn n) : ∀ (fuel : Nat) (env : RelBoundsEnv) (s : Store) (xs : Arr), EnvSound env s → provesNonNeg env i = true → s a = some (.arr xs) → ∃ sOut curOut xsOut, execWhile a i valFn stepFn fuel s = .ok sOut ∧ execWhile a i valFn stepFn fuel s ≠ .err .outOfBounds ∧ sOut i = some (.int curOut) ∧ 0 ≤ curOut ∧ sOut a = some (.arr xsOut) ∧ xsOut.length = xs.length := by
  intro fuel; induction fuel with
  | zero => intro env s xs hs hnn hsa; obtain ⟨cur, hsi, hge0⟩ := nonNeg_sound env.length env s i hs hnn; exact ⟨s, cur, xs, rfl, by simp [execWhile], hsi, hge0, hsa, rfl⟩
  | succ _ ih =>
      intro env s xs hs hnn hsa; obtain ⟨cur, hsi, hge0⟩ := nonNeg_sound env.length env s i hs hnn
      refine Decidable.byCases (p := cur < (xs.length : Int)) (fun hlt => ?_) (fun hge => ?_)
      · have hG : evalCond s (.fact (.ltLen i a)) = some true := by simp [evalCond, evalFact, hsi, hsa, hlt]
        obtain ⟨_, _, _, xs', s', _, _, _, hstep, _, _, hsa', hlen', hs'⟩ := while_step_sound env s a i xs valFn stepFn hNe hs hnn hsa hMono hG
        obtain ⟨sOut, curOut, xsOut, hexec, _, hsiO, hgeO, hsaO, hlenO⟩ := ih [.nonNeg i] s' xs' hs' (by simp [provesNonNeg, provesNonNegFuel, provesNonNeg0]) hsa'
        exact ⟨sOut, curOut, xsOut, by simp [execWhile, hstep, hexec], by simp [execWhile, hstep, hexec], hsiO, hgeO, hsaO, hlenO.trans hlen'⟩
      · have hstep : whileIterStep a i valFn stepFn s = .ok none := by simp [whileIterStep, evalCond, evalFact, hsi, hsa, hge]
        exact ⟨s, cur, xs, by simp [execWhile, hstep], by simp [execWhile, hstep], hsi, hge0, hsa, rfl⟩
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.while_mono_no_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.while_mono_no_oob
/-- Theorem 15 (Pillar b): `for i in 0..a.len` body proves `0 ≤ i < a.len` at every `k < a.len` and terminates at `a.len`. -/
theorem forRange_sound (env : RelBoundsEnv) (s : Store) (a i : Var) (xs : Arr) (valFn : Int → Int) (hNe : i ≠ a) (hs : EnvSound env s) (hsa : s a = some (.arr xs)) : (∀ k : Nat, k < xs.length → let sk := updateStore s i (.int k)
      EnvSound (forRangeBodyEnv env i a) sk ∧ provesInBounds (forRangeBodyEnv env i a) a i = true ∧
      evalArrayGet sk a i ≠ .err .outOfBounds ∧ ∀ v, evalArraySet sk a i v ≠ .err .outOfBounds) ∧
    (∀ fuel : Nat, xs.length ≤ fuel →
      ∃ sFin xsFin, execWhile a i valFn (· + 1) fuel (updateStore s i (.int 0)) = .ok sFin ∧
        sFin i = some (.int xs.length) ∧ sFin a = some (.arr xsFin) ∧ xsFin.length = xs.length) := by
  refine ⟨fun k hk => ?_, fun fuel hfuel => ?_⟩
  · let sk := updateStore s i (.int k)
    have hsInit : EnvSound (forRangeInitEnv env i) sk := fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht; (· exact ⟨k, ite_eq_left rfl, by omega⟩); (· exact invalidate_sound env s i (.int k) hs f ht)
    have hG : evalCond sk (.fact (.ltLen i a)) = some true := by simp [evalCond, evalFact, sk, updateStore, hNe.symm, hsa]; omega
    have hsB := narrowCond_sound (forRangeInitEnv env i) sk (.fact (.ltLen i a)) true hsInit hG
    have hbB : provesInBounds (forRangeBodyEnv env i a) a i = true := by
      simp [forRangeBodyEnv, whileBodyEnv, forRangeInitEnv, narrowCond, provesInBounds, provesNonNeg, provesNonNegFuel, provesNonNeg0, provesLtLen, provesLtLenFuel, provesLtLen0]
    have htot := inBounds_ops_total _ sk a i hsB hbB; exact ⟨hsB, hbB, htot.2.1, fun v => (htot.2.2 v).2⟩
  · have hLoop : ∀ (f : Nat) (st : Store) (cur : Int) (ys : Arr),
        st i = some (.int cur) → 0 ≤ cur → cur ≤ (ys.length : Int) → st a = some (.arr ys) → (ys.length : Int) - cur ≤ (f : Int) →
        ∃ sFin ysFin, execWhile a i valFn (· + 1) f st = .ok sFin ∧ sFin i = some (.int ys.length) ∧ sFin a = some (.arr ysFin) ∧ ysFin.length = ys.length := by
      intro f; induction f with
      | zero => intro st cur ys hsi _ hle hsa' hrem; exact ⟨st, ys, rfl, (show cur = (ys.length : Int) by omega) ▸ hsi, hsa', rfl⟩
      | succ _ ih =>
          intro st cur ys hsi hge0 hle hsa' hrem
          refine Decidable.byCases (p := cur < (ys.length : Int)) (fun hlt => ?_) (fun hge => ?_)
          · have hG : evalCond st (.fact (.ltLen i a)) = some true := by simp [evalCond, evalFact, hsi, hsa', hlt]
            have hstNN : EnvSound [.nonNeg i] st := fun g hg => by rcases List.mem_cons.mp hg with rfl | hnil; (· exact ⟨cur, hsi, hge0⟩); (· cases hnil)
            obtain ⟨_, _, cur0, ys', st', hsi0, _, _, hstep, hsi', _, hsa'', hlen', _⟩ :=
              while_step_sound [.nonNeg i] st a i ys valFn (· + 1) hNe hstNN (by simp [provesNonNeg, provesNonNegFuel, provesNonNeg0]) hsa' (fun n _ => by omega) hG
            rw [hsi] at hsi0; injection hsi0 with hv; injection hv with hc0; subst hc0
            obtain ⟨sFin, ysFin, hexec, hsiF, hsaF, hlenF⟩ := ih st' (cur + 1) ys' hsi' (by omega) (by omega) hsa'' (by omega)
            exact ⟨sFin, ysFin, by simp [execWhile, hstep, hexec], by simpa [hlen'] using hsiF, hsaF, hlenF.trans hlen'⟩
          · have hstep : whileIterStep a i valFn (· + 1) st = .ok none := by simp [whileIterStep, evalCond, evalFact, hsi, hsa', hge]
            exact ⟨st, ys, by simp [execWhile, hstep], (show cur = (ys.length : Int) by omega) ▸ hsi, hsa', rfl⟩
    exact hLoop fuel (updateStore s i (.int 0)) 0 xs (ite_eq_left rfl) (by omega) (by omega) ((ite_eq_right hNe.symm).trans hsa) (by omega)
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.forRange_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.forRange_sound
/-! ## Section 6: Fail-Closed Negative-Control Counterexamples (Pillars b, c, d) -/
def buggyRemoveOnlyKey (env : RelBoundsEnv) (k m : Var) : RelBoundsEnv := env.filter (fun f => f != .inMap k m)
def mkStore2 (x : Var) (vx : Val) (y : Var) (vy : Val) : Store := updateStore (updateStore (fun _ => none) x vx) y vy
def mkStore3 (x : Var) (vx : Val) (y : Var) (vy : Val) (z : Var) (vz : Val) : Store := updateStore (mkStore2 x vx y vy) z vz
/-- Theorem 16 (Neg Controls 1 & 2): Rebinding `i` or `a.pop()` without invalidation hits `#outOfBounds`; `onRebind`/`onArrayPop` fail closed. -/
theorem neg_rebind_pop_oob : let s0 := mkStore2 0 (.arr [10, 20]) 1 (.int 1); let env : RelBoundsEnv := [.nonNeg 1, .ltLen 1 0, .lenPos 0]
    let sR := updateStore s0 1 (.int (-1)); let sP := updateStore s0 0 (.arr [10])
    provesInBounds env 0 1 = true ∧ evalArrayGet s0 0 1 = .ok 20 ∧ evalArrayGet sR 0 1 = .err .outOfBounds ∧
    evalArraySet sR 0 1 99 = .err .outOfBounds ∧ ¬ EnvSound env sR ∧ provesInBounds (onRebind env 1) 0 1 = false ∧ EnvSound (onRebind env 1) sR ∧
    arrayPop [10, 20] = .ok [10] ∧ evalArrayGet sP 0 1 = .err .outOfBounds ∧ evalArraySet sP 0 1 99 = .err .outOfBounds ∧
    ¬ EnvSound env sP ∧ provesInBounds (onArrayPop env 0) 0 1 = false ∧ EnvSound (onArrayPop env 0) sP := by
  intro s0 env sR sP
  have hs0 : EnvSound env s0 := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1; (· exact ⟨1, rfl, by omega⟩)
    rcases List.mem_cons.mp h1 with rfl | h2; (· exact ⟨1, [10, 20], rfl, rfl, by decide⟩)
    rcases List.mem_cons.mp h2 with rfl | h3; (· exact ⟨[10, 20], rfl, by decide⟩); (· cases h3)
  refine ⟨by simp [env, provesInBounds, provesNonNeg, provesNonNegFuel, provesNonNeg0, provesLtLen, provesLtLenFuel, provesLtLen0],
    rfl, rfl, rfl, ?_, by simp [env, onRebind, invalidateVar, factMentions, provesInBounds, provesNonNeg, provesNonNegFuel, provesNonNeg0],
    invalidate_sound env s0 1 (.int (-1)) hs0, rfl, rfl, rfl, ?_,
    by simp [env, onArrayPop, invalidateVar, factMentions, provesInBounds, provesLtLen, provesLtLenFuel, provesLtLen0],
    invalidate_sound env s0 0 (.arr [10]) hs0⟩
  · intro hb; obtain ⟨n, hsi, hge⟩ := hb (.nonNeg 1) (List.mem_cons_self ..); simp [sR, updateStore] at hsi; omega
  · intro hb; obtain ⟨n, xs, hsi, hsa, hlt⟩ := hb (.ltLen 1 0) (by simp [env]); simp [sP, s0, mkStore2, updateStore] at hsi hsa; rcases hsi with rfl; rcases hsa with rfl; simp at hlt
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.neg_rebind_pop_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.neg_rebind_pop_oob
/-- Theorem 17 (Neg Controls 3 & 4): Rebinding `k` or selective `buggyRemoveOnlyKey` with aliased `k2` hits `#notFound`. -/
theorem neg_key_rem_nf : let s0 := mkStore3 0 (.map [(42, 7)]) 1 (.int 42) 2 (.int 42); let env : RelBoundsEnv := [.inMap 1 0, .inMap 2 0]
    let sRK := updateStore s0 1 (.int 99); let sRm := updateStore s0 0 (.map (mapRemove [(42, 7)] 42)); let bEnv := buggyRemoveOnlyKey env 1 0
    provesInMap env 1 0 = true ∧ evalMapGet s0 0 1 = .ok 7 ∧ evalMapGet sRK 0 1 = .err .notFound ∧ ¬ EnvSound env sRK ∧
    provesInMap (onRebind env 1) 1 0 = false ∧ EnvSound (onRebind env 1) sRK ∧ provesInMap bEnv 2 0 = true ∧ evalMapGet sRm 0 2 = .err .notFound ∧
    ¬ EnvSound bEnv sRm ∧ provesInMap (onMapRemove env 0) 1 0 = false ∧ provesInMap (onMapRemove env 0) 2 0 = false ∧ EnvSound (onMapRemove env 0) sRm := by
  intro s0 env sRK sRm bEnv
  have hs0 : EnvSound env s0 := fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1; (· exact ⟨42, [(42, 7)], rfl, rfl, rfl⟩)
    rcases List.mem_cons.mp h1 with rfl | h2; (· exact ⟨42, [(42, 7)], rfl, rfl, rfl⟩); (· cases h2)
  refine ⟨rfl, rfl, rfl, ?_, rfl, invalidate_sound env s0 1 (.int 99) hs0, rfl, rfl, ?_, rfl, rfl, invalidate_sound env s0 0 (.map (mapRemove [(42, 7)] 42)) hs0⟩
  · intro hb; obtain ⟨_, _, hsk, hsm, hmc⟩ := hb (.inMap 1 0) (List.mem_cons_self ..); simp [sRK, s0, mkStore3, mkStore2, updateStore] at hsk hsm; rcases hsk with rfl; rcases hsm with rfl; cases hmc
  · intro hb; obtain ⟨_, _, hsk, hsm, hmc⟩ := hb (.inMap 2 0) (by decide); simp [sRm, s0, mkStore3, mkStore2, updateStore, mapRemove] at hsk hsm; rcases hsk with rfl; rcases hsm with rfl; cases hmc
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.neg_key_rem_nf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.neg_key_rem_nf
/-- Theorem 18 (Neg Controls 5 & 6): `if k1 in m` / `not in` (else) never bleed to `k2 ≠ k1`; unguarded/decrementing `while` hits `#outOfBounds`. -/
theorem neg_bleed_while_oob : let sMap := mkStore3 0 (.map [(42, 7)]) 1 (.int 42) 2 (.int 99)
    let envT := narrowCond [] (.fact (.inMap 1 0)) true; let envE := narrowCond [] (.notInMap 1 0) false
    let sNeg := mkStore2 0 (.arr [10, 20]) 1 (.int (-1)); let sDec := mkStore2 0 (.arr [10, 20]) 1 (.int 0)
    evalCond sMap (.fact (.inMap 1 0)) = some true ∧ evalCond sMap (.notInMap 1 0) = some false ∧
    provesInMap envT 1 0 = true ∧ provesInMap envE 1 0 = true ∧ evalMapGet sMap 0 1 = .ok 7 ∧
    provesInMap envT 2 0 = false ∧ provesInMap envE 2 0 = false ∧ evalMapGet sMap 0 2 = .err .notFound ∧
    ¬ FactHolds (.inMap 2 0) sMap ∧ evalCond sNeg (.fact (.ltLen 1 0)) = some true ∧
    execWhile 0 1 id (· + 1) 1 sNeg = .err .outOfBounds ∧ execWhile 0 1 id (· - 1) 2 sDec = .err .outOfBounds := by
  intro sMap envT envE sNeg sDec
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro hb; obtain ⟨_, _, hsk, hsm, hmc⟩ := hb; simp [sMap, mkStore3, mkStore2, updateStore] at hsk hsm; rcases hsk with rfl; rcases hsm with rfl; cases hmc
/-- info: 'ZedVerify.StaticRelBoundsTotalitySound.neg_bleed_while_oob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.StaticRelBoundsTotalitySound.neg_bleed_while_oob
end ZedVerify.StaticRelBoundsTotalitySound
