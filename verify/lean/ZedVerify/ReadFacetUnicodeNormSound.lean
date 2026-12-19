/-
  ZedVerify.ReadFacetUnicodeNormSound — Zero-trust Lean 4 proofs (`--trust=0`):
  1. UAX #15 canonical/compatibility normalization (`nfc`, `nfd`, `nfkc`, `nfkd`) idempotence
     over canonical combining classes (CCC), starter decomposition, and blocking recomposition.
  2. ASCII fast-path identity (`cp < 128`): `nfc = nfd = nfkc = nfkd = id` with `O(n)`
     zero-reallocation `Cow` borrow semantics.
  3. RFC 3629 UTF-8 valid scalar-value `::chars` round-trip bijection
     (`encodeUtf8 (decodeChars bs) = bs` and `decodeChars (encodeUtf8 cs) = some cs`).
  4. Compile-time constant-folding (`primop_canon` idempotence collapse) vs runtime
     `PrimOp::StrChars`/`StrNfc`/`StrNfd`/`StrNfkc`/`StrNfkd` lowering equivalence.
  All proofs use Lean 4 core only (`--trust=0 -DwarningAsError=true`, 0 sorry, 0 custom axioms).
-/
namespace ZedVerify.ReadFacetUnicodeNormSound

/-! ## Part 1: UAX #15 CCC, Decomposition, Canonical Ordering, Composition & Idempotence -/
inductive NormForm where | nfc | nfd | nfkc | nfkd deriving DecidableEq
def isUnicodeScalar (cp : Nat) : Prop := cp ≤ 0x10FFFF ∧ ¬(0xD800 ≤ cp ∧ cp ≤ 0xDFFF)
def isAsciiScalar (cp : Nat) : Bool := decide (cp < 128)
def isAsciiSeq (xs : List Nat) : Bool := xs.all isAsciiScalar
structure NormTable where
  ccc : Nat → Nat
  decompCanon : Nat → List Nat
  decompCompat : Nat → List Nat
  composePair : Nat → Nat → Option Nat
  ascii_ccc : ∀ cp, cp < 128 → ccc cp = 0
  ascii_decomp_canon : ∀ cp, cp < 128 → decompCanon cp = [cp]
  ascii_decomp_compat : ∀ cp, cp < 128 → decompCompat cp = [cp]
  ascii_compose_none : ∀ a b, a < 128 → b < 128 → composePair a b = none
  decomp_canon_idemp : ∀ cp c, c ∈ decompCanon cp → decompCanon c = [c]
  decomp_compat_idemp : ∀ cp c, c ∈ decompCompat cp → decompCompat c = [c]
  decomp_canon_scalar : ∀ cp, isUnicodeScalar cp → ∀ c ∈ decompCanon cp, isUnicodeScalar c
  decomp_compat_scalar : ∀ cp, isUnicodeScalar cp → ∀ c ∈ decompCompat cp, isUnicodeScalar c
  compose_starter : ∀ s c comp, composePair s c = some comp → ccc s = 0 ∧ ccc comp = 0
  compose_decomp_canon : ∀ s c comp, composePair s c = some comp → decompCanon comp = decompCanon s ++ [c]
  compose_decomp_compat : ∀ s c comp, composePair s c = some comp → decompCompat comp = decompCompat s ++ [c]
  compose_scalar : ∀ s c comp, isUnicodeScalar s → isUnicodeScalar c → composePair s c = some comp → isUnicodeScalar comp
def decompOne (T : NormTable) (compat : Bool) (cp : Nat) : List Nat := if compat then T.decompCompat cp else T.decompCanon cp
def decompSeq (T : NormTable) (compat : Bool) (xs : List Nat) : List Nat := xs.flatMap (decompOne T compat)
def IsDecomposed (T : NormTable) (compat : Bool) (xs : List Nat) : Prop := ∀ c ∈ xs, decompOne T compat c = [c]
def insertComb (ccc : Nat → Nat) (x : Nat) : List Nat → List Nat | [] => [x] | y :: ys => if ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y then x :: y :: ys else y :: insertComb ccc x ys
def canonOrder (ccc : Nat → Nat) : List Nat → List Nat | [] => [] | x :: xs => insertComb ccc x (canonOrder ccc xs)
def IsCanonOrdered (ccc : Nat → Nat) : List Nat → Prop | [] | [_] => True | x :: y :: rest => (ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y) ∧ IsCanonOrdered ccc (y :: rest)
def composeRun (T : NormTable) (s : Nat) (pending : List Nat) (lastCcc : Nat) : List Nat → List Nat
  | [] => s :: pending
  | c :: cs =>
      match if (lastCcc == 0 || lastCcc < T.ccc c) then T.composePair s c else none with
      | some comp => composeRun T comp pending lastCcc cs
      | none => if T.ccc c = 0 then s :: pending ++ composeRun T c [] 0 cs else composeRun T s (pending ++ [c]) (T.ccc c) cs
def canonCompose (T : NormTable) : List Nat → List Nat | [] => [] | x :: xs => if T.ccc x = 0 then composeRun T x [] 0 xs else x :: canonCompose T xs
def norm (T : NormTable) (f : NormForm) (xs : List Nat) : List Nat :=
  let compat := match f with | .nfkc | .nfkd => true | .nfc | .nfd => false
  let comp := match f with | .nfc | .nfkc => true | .nfd | .nfkd => false
  let ordered := canonOrder T.ccc (decompSeq T compat xs)
  if comp then canonCompose T ordered else ordered
private theorem decomp_seq_is_decomposed (T : NormTable) (compat : Bool) (xs : List Nat) :
    IsDecomposed T compat (decompSeq T compat xs) := by
  intro c hc; rw [decompSeq, List.mem_flatMap] at hc; rcases hc with ⟨cp, _, hmem⟩
  cases compat; exact T.decomp_canon_idemp cp c hmem; exact T.decomp_compat_idemp cp c hmem
private theorem decomp_seq_of_decomposed (T : NormTable) (compat : Bool) (xs : List Nat)
    (h : IsDecomposed T compat xs) : decompSeq T compat xs = xs := by
  induction xs with | nil => rfl | cons x xs ih =>
      simp only [decompSeq, List.flatMap_cons, h x (List.mem_cons_self ..), List.singleton_append]
      exact congrArg (x :: ·) (ih fun c hc => h c (List.mem_cons_of_mem x hc))
theorem decomp_seq_idemp (T : NormTable) (compat : Bool) (xs : List Nat) :
    decompSeq T compat (decompSeq T compat xs) = decompSeq T compat xs :=
  decomp_seq_of_decomposed T compat _ (decomp_seq_is_decomposed T compat xs)
private theorem decomp_seq_scalars (T : NormTable) (compat : Bool) (xs : List Nat)
    (h : ∀ x ∈ xs, isUnicodeScalar x) : ∀ c ∈ decompSeq T compat xs, isUnicodeScalar c := by
  intro c hc; rw [decompSeq, List.mem_flatMap] at hc; rcases hc with ⟨x, hx, hcx⟩
  cases compat; exact T.decomp_canon_scalar x (h x hx) c hcx; exact T.decomp_compat_scalar x (h x hx) c hcx
private theorem insert_comb_preserves_ordered (ccc : Nat → Nat) (x : Nat) (xs : List Nat)
    (h : IsCanonOrdered ccc xs) : IsCanonOrdered ccc (insertComb ccc x xs) := by
  induction xs with | nil => trivial | cons y ys ih =>
      unfold insertComb; by_cases hxy : ccc x = 0 ∨ ccc y = 0 ∨ ccc x ≤ ccc y
      · simp only [hxy, ↓reduceIte]; exact ⟨hxy, h⟩
      · simp only [hxy, ↓reduceIte]; cases ys with
        | nil => exact ⟨Or.inr (Or.inr (by omega)), trivial⟩
        | cons z zs =>
            rcases h with ⟨hyz, hzs⟩; have ih' := ih hzs
            by_cases hxz : ccc x = 0 ∨ ccc z = 0 ∨ ccc x ≤ ccc z
            · simp only [insertComb, hxz, ↓reduceIte] at ih' ⊢; exact ⟨Or.inr (Or.inr (by omega)), ih'⟩
            · simp only [insertComb, hxz, ↓reduceIte] at ih' ⊢; exact ⟨hyz, ih'⟩
private theorem canon_order_is_ordered (ccc : Nat → Nat) (xs : List Nat) : IsCanonOrdered ccc (canonOrder ccc xs) := by
  induction xs with | nil => trivial | cons x xs ih => exact insert_comb_preserves_ordered ccc x _ ih
private theorem canon_order_of_ordered (ccc : Nat → Nat) (xs : List Nat) (h : IsCanonOrdered ccc xs) : canonOrder ccc xs = xs := by
  induction xs with | nil => rfl | cons x xs ih => cases xs with
      | nil => rfl
      | cons y ys => rcases h with ⟨hxy, hrest⟩; rw [canonOrder, ih hrest]; simp only [insertComb, hxy, ↓reduceIte]
theorem canon_order_idemp (ccc : Nat → Nat) (xs : List Nat) : canonOrder ccc (canonOrder ccc xs) = canonOrder ccc xs :=
  canon_order_of_ordered ccc _ (canon_order_is_ordered ccc xs)
private theorem canon_order_mem (ccc : Nat → Nat) (c : Nat) (xs : List Nat) : c ∈ canonOrder ccc xs ↔ c ∈ xs := by
  have hins : ∀ x ys, c ∈ insertComb ccc x ys ↔ c = x ∨ c ∈ ys := by
    intro x ys; induction ys with
    | nil => simp [insertComb]
    | cons y ys ih =>
        unfold insertComb; split
        · simp [List.mem_cons]
        · simp only [List.mem_cons, ih]
          exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*], fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩
  induction xs with | nil => simp [canonOrder] | cons x xs ih => simp [canonOrder, hins, ih]
private theorem insert_comb_append_lt (ccc : Nat → Nat) (c : Nat) (p r : List Nat)
    (hc : 0 < ccc c) (hp : ∀ x ∈ p, 0 < ccc x ∧ ccc x < ccc c) : insertComb ccc c (p ++ r) = p ++ insertComb ccc c r := by
  induction p with | nil => rfl | cons a as ih =>
      have ⟨h0, hlt⟩ := hp a (List.mem_cons_self ..)
      have hneg : ¬(ccc c = 0 ∨ ccc a = 0 ∨ ccc c ≤ ccc a) := by omega
      simp only [List.cons_append, insertComb, hneg, ↓reduceIte]
      exact congrArg (a :: ·) (ih fun q hq => hp q (List.mem_cons_of_mem a hq))
private theorem canon_order_append_right (ccc : Nat → Nat) (xs ys : List Nat) :
    canonOrder ccc (xs ++ ys) = canonOrder ccc (xs ++ canonOrder ccc ys) := by
  induction xs with | nil => exact (canon_order_idemp ccc ys).symm | cons x xs ih => simp only [List.cons_append, canonOrder, ih]
private theorem ordered_tail (ccc : Nat → Nat) (x : Nat) (xs : List Nat) (h : IsCanonOrdered ccc (x :: xs)) :
    IsCanonOrdered ccc xs := by cases xs with | nil => trivial | cons _ _ => exact h.2
private theorem ordered_append_tail (ccc : Nat → Nat) (xs ys : List Nat) (h : IsCanonOrdered ccc (xs ++ ys)) :
    IsCanonOrdered ccc ys := by induction xs with | nil => exact h | cons x xs ih => exact ih (ordered_tail ccc x _ h)
private theorem ordered_pending_le_next (ccc : Nat → Nat) (p : List Nat) (c : Nat) (r : List Nat)
    (h : IsCanonOrdered ccc (p ++ c :: r)) (hc : 0 < ccc c) (hp : ∀ x ∈ p, 0 < ccc x) : ∀ x ∈ p, ccc x ≤ ccc c := by
  induction p with | nil => intro _ hx; cases hx | cons a as ih =>
      have ha0 := hp a (List.mem_cons_self ..)
      cases as with
      | nil => simp only [List.singleton_append] at h; intro x hx; simp only [List.mem_singleton] at hx; subst hx; rcases h.1 with h0 | h0 | hle <;> omega
      | cons b bs =>
          simp only [List.cons_append] at h; have hb_le := ih h.2 (fun x hx => hp x (List.mem_cons_of_mem a hx))
          have hbc := hb_le b (List.mem_cons_self ..); have hb0 := hp b (List.mem_cons_of_mem a (List.mem_cons_self ..))
          intro x hx; rcases List.mem_cons.mp hx with rfl | hmem
          · rcases h.1 with h0 | h0 | hle <;> omega
          · exact hb_le x hmem
private theorem ordered_append_drop_mid (ccc : Nat → Nat) (p : List Nat) (c : Nat) (r : List Nat)
    (h : IsCanonOrdered ccc (p ++ c :: r)) (hp : ∀ x ∈ p, 0 < ccc x ∧ ccc x < ccc c) :
    IsCanonOrdered ccc (p ++ r) ∧ IsCanonOrdered ccc (c :: r) := by
  induction p with | nil => exact ⟨ordered_tail ccc c r h, h⟩ | cons a as ih => cases as with
      | nil =>
          simp only [List.singleton_append] at h ⊢; rcases h with ⟨_, hcr⟩; refine ⟨?_, hcr⟩
          cases r with | nil => trivial | cons b bs =>
              have ⟨ha0, halt⟩ := hp a (List.mem_cons_self ..); rcases hcr with ⟨hcb, hbs⟩; refine ⟨?_, hbs⟩
              rcases hcb with hc0 | hb0 | hle; · omega
              · exact Or.inr (Or.inl hb0)
              · exact Or.inr (Or.inr (by omega))
      | cons b bs =>
          simp only [List.cons_append] at h ⊢; rcases h with ⟨hab, hrest⟩
          have ⟨h1, h2⟩ := ih hrest (fun x hx => hp x (List.mem_cons_of_mem a hx)); exact ⟨⟨hab, h1⟩, h2⟩
private theorem canon_order_move_combiner (ccc : Nat → Nat) (c : Nat) (pending rest : List Nat)
    (hc : 0 < ccc c) (hp : ∀ p ∈ pending, 0 < ccc p ∧ ccc p < ccc c)
    (hord : IsCanonOrdered ccc (pending ++ c :: rest)) : canonOrder ccc (c :: (pending ++ rest)) = pending ++ c :: rest := by
  have ⟨hpr, hcr⟩ := ordered_append_drop_mid ccc pending c rest hord hp
  simp only [canonOrder, canon_order_of_ordered ccc (pending ++ rest) hpr]; rw [insert_comb_append_lt ccc c pending rest hc hp]
  cases rest with | nil => rfl | cons r rs => rcases hcr with ⟨hcr1, _⟩; simp only [insertComb, hcr1, ↓reduceIte]
private theorem compose_run_scalars (T : NormTable) (s : Nat) (p : List Nat) (lc : Nat) (cs : List Nat)
    (hs : isUnicodeScalar s) (hp : ∀ x ∈ p, isUnicodeScalar x) (hcs : ∀ c ∈ cs, isUnicodeScalar c) :
    ∀ x ∈ composeRun T s p lc cs, isUnicodeScalar x := by
  induction cs generalizing s p lc with
  | nil => intro x hx; simp only [composeRun, List.mem_cons] at hx; rcases hx with rfl | hm; exact hs; exact hp x hm
  | cons c cs ih =>
      have hc := hcs c (List.mem_cons_self ..); have htail : ∀ y ∈ cs, isUnicodeScalar y := fun y hy => hcs y (List.mem_cons_of_mem c hy)
      unfold composeRun; split
      · rename_i comp hmatch
        have hpair : T.composePair s c = some comp := by
          by_cases hu : (lc == 0 || lc < T.ccc c) = true; simpa [hu] using hmatch; simp [hu] at hmatch
        exact ih comp p lc (T.compose_scalar s c comp hs hc hpair) hp htail
      · split
        · intro x hx; simp only [List.mem_cons, List.mem_append] at hx
          rcases hx with (rfl | hm) | hr; exact hs; exact hp x hm; exact ih c [] 0 hc (fun _ h => by cases h) htail x hr
        · exact ih s (p ++ [c]) (T.ccc c) hs (fun y hy => by
            rw [List.mem_append, List.mem_singleton] at hy; rcases hy with hy | rfl; exact hp y hy; exact hc) htail
private theorem canon_compose_scalars (T : NormTable) (xs : List Nat) (h : ∀ x ∈ xs, isUnicodeScalar x) :
    ∀ y ∈ canonCompose T xs, isUnicodeScalar y := by
  induction xs with | nil => intro _ hy; cases hy | cons x xs ih =>
      have hx := h x (List.mem_cons_self ..); have hxs : ∀ y ∈ xs, isUnicodeScalar y := fun y hy => h y (List.mem_cons_of_mem x hy)
      unfold canonCompose; split
      · exact compose_run_scalars T x [] 0 xs hx (fun _ h0 => by cases h0) hxs
      · intro y hy; rcases List.mem_cons.mp hy with rfl | hm; exact hx; exact ih hxs y hm
private theorem canon_order_decomp_compose_run (T : NormTable) (compat : Bool)
    (s : Nat) (p : List Nat) (lc : Nat) (cs : List Nat)
    (hp_dec : IsDecomposed T compat p) (hcs_dec : IsDecomposed T compat cs)
    (hp_ccc : (lc = 0 ∧ p = []) ∨ (0 < lc ∧ ∀ x ∈ p, 0 < T.ccc x ∧ T.ccc x ≤ lc))
    (hord : IsCanonOrdered T.ccc (p ++ cs)) :
    canonOrder T.ccc (decompSeq T compat (composeRun T s p lc cs)) = canonOrder T.ccc (decompOne T compat s ++ p ++ cs) := by
  induction cs generalizing s p lc with
  | nil => simp only [composeRun, decompSeq, List.flatMap_cons, List.append_nil]; rw [← decompSeq, decomp_seq_of_decomposed T compat p hp_dec]
  | cons c cs ih =>
      have hc_dec := hcs_dec c (List.mem_cons_self ..); have htail_dec : IsDecomposed T compat cs := fun x hx => hcs_dec x (List.mem_cons_of_mem c hx)
      unfold composeRun; split
      · rename_i comp hmatch; split at hmatch
        · rename_i hunb
          have hdecomp : decompOne T compat comp = decompOne T compat s ++ [c] := by
            cases compat; exact T.compose_decomp_canon s c comp hmatch; exact T.compose_decomp_compat s c comp hmatch
          have hunb' : lc = 0 ∨ lc < T.ccc c := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hunb; exact hunb
          rcases hp_ccc with ⟨hl0, hpnil⟩ | ⟨hlpos, hpbound⟩
          · subst hl0; subst hpnil
            rw [ih comp [] 0 (fun _ h => by cases h) htail_dec (Or.inl ⟨rfl, rfl⟩) (ordered_tail T.ccc c cs hord)]; simp [hdecomp, List.append_assoc]
          · have hcc_pos : 0 < T.ccc c := by omega
            have hplt : ∀ x ∈ p, 0 < T.ccc x ∧ T.ccc x < T.ccc c := fun x hx => let ⟨h1, h2⟩ := hpbound x hx; ⟨h1, by omega⟩
            have ⟨hpr_ord, _⟩ := ordered_append_drop_mid T.ccc p c cs hord hplt
            rw [ih comp p lc hp_dec htail_dec (Or.inr ⟨hlpos, hpbound⟩) hpr_ord, hdecomp, List.append_assoc,
                List.append_assoc, List.singleton_append, canon_order_append_right T.ccc (decompOne T compat s) (c :: (p ++ cs)),
                canon_order_move_combiner T.ccc c p cs hcc_pos hplt hord, List.append_assoc]
        · cases hmatch
      · split
        · simp only [decompSeq, List.flatMap_cons, List.flatMap_append]
          rw [← decompSeq, decomp_seq_of_decomposed T compat p hp_dec, ← decompSeq, canon_order_append_right T.ccc (decompOne T compat s ++ p) _,
              ih c [] 0 (fun _ h => by cases h) htail_dec (Or.inl ⟨rfl, rfl⟩)
                (ordered_tail T.ccc c cs (ordered_append_tail T.ccc p (c :: cs) hord)), hc_dec, List.append_nil, List.singleton_append]
          exact (canon_order_append_right T.ccc (decompOne T compat s ++ p) (c :: cs)).symm
        · rename_i hcne; have hc_pos : 0 < T.ccc c := by omega
          have hp_dec' : IsDecomposed T compat (p ++ [c]) := fun x hx => by
            rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl; exact hp_dec x hx; exact hc_dec
          have hp_pos : ∀ x ∈ p, 0 < T.ccc x := by
            rcases hp_ccc with ⟨_, hpnil⟩ | ⟨_, hpb⟩; subst hpnil; intro _ h; cases h; intro x hx; exact (hpb x hx).1
          have hp_le := ordered_pending_le_next T.ccc p c cs hord hc_pos hp_pos
          have hp_ccc' : (T.ccc c = 0 ∧ p ++ [c] = []) ∨ (0 < T.ccc c ∧ ∀ x ∈ p ++ [c], 0 < T.ccc x ∧ T.ccc x ≤ T.ccc c) :=
            Or.inr ⟨hc_pos, fun x hx => by
              rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl
              · exact ⟨hp_pos x hx, hp_le x hx⟩
              · exact ⟨hc_pos, Nat.le_refl _⟩⟩
          simpa [List.append_assoc] using ih s (p ++ [c]) (T.ccc c) hp_dec' htail_dec hp_ccc' (by simpa [List.append_assoc] using hord)
theorem canon_order_decomp_compose (T : NormTable) (compat : Bool) (xs : List Nat)
    (hdec : IsDecomposed T compat xs) (hord : IsCanonOrdered T.ccc xs) :
    canonOrder T.ccc (decompSeq T compat (canonCompose T xs)) = xs := by
  induction xs with | nil => rfl | cons x xs ih =>
      have hx_dec := hdec x (List.mem_cons_self ..); have hxs_dec : IsDecomposed T compat xs := fun c hc => hdec c (List.mem_cons_of_mem x hc)
      have hxs_ord := ordered_tail T.ccc x xs hord; unfold canonCompose; split
      · rw [canon_order_decomp_compose_run T compat x [] 0 xs (fun _ h => by cases h) hxs_dec (Or.inl ⟨rfl, rfl⟩) hxs_ord,
            hx_dec, List.append_nil, List.singleton_append]; exact canon_order_of_ordered T.ccc (x :: xs) hord
      · simp only [decompSeq, List.flatMap_cons, hx_dec, List.singleton_append]; rw [← decompSeq, canonOrder, ih hxs_dec hxs_ord]
        cases xs with | nil => rfl | cons r rs => simp only [insertComb, hord.1, ↓reduceIte]
theorem nfd_of_nfc (T : NormTable) (xs : List Nat) : norm T .nfd (norm T .nfc xs) = norm T .nfd xs := by
  simp only [norm, ↓reduceIte, Bool.false_eq_true]
  exact canon_order_decomp_compose T false _ (fun c hc => decomp_seq_is_decomposed T false xs c ((canon_order_mem T.ccc c _).mp hc)) (canon_order_is_ordered T.ccc _)
theorem nfkd_of_nfkc (T : NormTable) (xs : List Nat) : norm T .nfkd (norm T .nfkc xs) = norm T .nfkd xs := by
  simp only [norm, ↓reduceIte, Bool.false_eq_true]
  exact canon_order_decomp_compose T true _ (fun c hc => decomp_seq_is_decomposed T true xs c ((canon_order_mem T.ccc c _).mp hc)) (canon_order_is_ordered T.ccc _)
theorem nfd_idemp (T : NormTable) (xs : List Nat) : norm T .nfd (norm T .nfd xs) = norm T .nfd xs := by
  simp only [norm, ↓reduceIte, Bool.false_eq_true]
  rw [decomp_seq_of_decomposed T false _ (fun c hc => decomp_seq_is_decomposed T false xs c ((canon_order_mem T.ccc c _).mp hc)), canon_order_idemp]
theorem nfkd_idemp (T : NormTable) (xs : List Nat) : norm T .nfkd (norm T .nfkd xs) = norm T .nfkd xs := by
  simp only [norm, ↓reduceIte, Bool.false_eq_true]
  rw [decomp_seq_of_decomposed T true _ (fun c hc => decomp_seq_is_decomposed T true xs c ((canon_order_mem T.ccc c _).mp hc)), canon_order_idemp]
theorem nfc_idemp (T : NormTable) (xs : List Nat) : norm T .nfc (norm T .nfc xs) = norm T .nfc xs := by
  have h := nfd_of_nfc T xs; simp only [norm, ↓reduceIte, Bool.false_eq_true] at h ⊢; rw [h]
theorem nfkc_idemp (T : NormTable) (xs : List Nat) : norm T .nfkc (norm T .nfkc xs) = norm T .nfkc xs := by
  have h := nfkd_of_nfkc T xs; simp only [norm, ↓reduceIte, Bool.false_eq_true] at h ⊢; rw [h]
theorem norm_idemp (T : NormTable) (f : NormForm) (xs : List Nat) : norm T f (norm T f xs) = norm T f xs := by
  cases f; exact nfc_idemp T xs; exact nfd_idemp T xs; exact nfkc_idemp T xs; exact nfkd_idemp T xs

/-! ## Part 2: ASCII Fast-Path Identity (`cp < 128`) & Zero-Reallocation Cost Model -/
theorem decomp_seq_ascii (T : NormTable) (compat : Bool) (xs : List Nat) (h : isAsciiSeq xs = true) :
    decompSeq T compat xs = xs := by
  apply decomp_seq_of_decomposed; intro c hc
  have hlt : c < 128 := by simpa [isAsciiScalar] using List.all_eq_true.mp h c hc
  cases compat; exact T.ascii_decomp_canon c hlt; exact T.ascii_decomp_compat c hlt
theorem canon_order_ascii (T : NormTable) (xs : List Nat) (h : isAsciiSeq xs = true) : canonOrder T.ccc xs = xs := by
  apply canon_order_of_ordered
  induction xs with | nil => trivial | cons x xs ih => cases xs with
      | nil => trivial
      | cons y ys =>
          have hx : x < 128 := by simpa [isAsciiScalar] using List.all_eq_true.mp h x (List.mem_cons_self ..)
          exact ⟨Or.inl (T.ascii_ccc x hx), ih (List.all_eq_true.mpr fun c hc => List.all_eq_true.mp h c (List.mem_cons_of_mem x hc))⟩
theorem canon_compose_ascii (T : NormTable) (xs : List Nat) (h : isAsciiSeq xs = true) : canonCompose T xs = xs := by
  have hrun : ∀ s cs, s < 128 → isAsciiSeq cs = true → composeRun T s [] 0 cs = s :: cs := by
    intro s cs hs hcs; induction cs generalizing s with
    | nil => rfl
    | cons c cs ih =>
        have hc : c < 128 := by simpa [isAsciiScalar] using List.all_eq_true.mp hcs c (List.mem_cons_self ..)
        simp only [composeRun, beq_self_eq_true, Bool.true_or, ↓reduceIte, T.ascii_compose_none s c hs hc, T.ascii_ccc c hc]
        exact congrArg (s :: ·) (ih c hc (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hcs x (List.mem_cons_of_mem c hx)))
  cases xs with | nil => rfl | cons x xs =>
      have hx : x < 128 := by simpa [isAsciiScalar] using List.all_eq_true.mp h x (List.mem_cons_self ..)
      simp only [canonCompose, T.ascii_ccc x hx, ↓reduceIte]
      exact hrun x xs hx (List.all_eq_true.mpr fun c hc => List.all_eq_true.mp h c (List.mem_cons_of_mem x hc))
theorem norm_ascii_identity (T : NormTable) (f : NormForm) (xs : List Nat) (h : isAsciiSeq xs = true) :
    norm T f xs = xs := by
  cases f <;> simp [norm, decomp_seq_ascii T _ xs h, canon_order_ascii T xs h, canon_compose_ascii T xs h]
def normFast (T : NormTable) (f : NormForm) (xs : List Nat) : List Nat := if isAsciiSeq xs then xs else norm T f xs
def normCow (T : NormTable) (f : NormForm) (xs : List Nat) : List Nat × Nat :=
  if isAsciiSeq xs then (xs, 0) else let out := norm T f xs; (out, out.length)
theorem norm_fast_path_eq (T : NormTable) (f : NormForm) (xs : List Nat) : normFast T f xs = norm T f xs := by
  unfold normFast; split
  · rename_i h; exact (norm_ascii_identity T f xs h).symm
  · rfl
theorem ascii_fast_path_zero_alloc (T : NormTable) (f : NormForm) (xs : List Nat) (h : isAsciiSeq xs = true) :
    (normCow T f xs).1 = xs ∧ (normCow T f xs).2 = 0 := by simp [normCow, h]

/-! ## Part 3: RFC 3629 UTF-8 Valid Scalar-Value `::chars` Round-Trip Bijection -/
def encodeScalar (cp : Nat) : List Nat :=
  if cp < 0x80 then [cp] else if cp < 0x800 then [0xC0 + cp / 64, 0x80 + cp % 64]
  else if cp < 0x10000 then [0xE0 + cp / 4096, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
  else [0xF0 + cp / 262144, 0x80 + (cp / 4096) % 64, 0x80 + (cp / 64) % 64, 0x80 + cp % 64]
def encodeUtf8 (cs : List Nat) : List Nat := cs.flatMap encodeScalar
def valid2 (b0 b1 : Nat) : Bool := decide (0xC2 ≤ b0 ∧ b0 ≤ 0xDF ∧ 0x80 ≤ b1 ∧ b1 < 0xC0)
def valid3 (b0 b1 b2 : Nat) : Bool :=
  decide (0xE0 ≤ b0 ∧ b0 ≤ 0xEF ∧ 0x80 ≤ b1 ∧ b1 < 0xC0 ∧ 0x80 ≤ b2 ∧ b2 < 0xC0 ∧ (b0 = 0xE0 → 0xA0 ≤ b1) ∧ (b0 = 0xED → b1 < 0xA0))
def valid4 (b0 b1 b2 b3 : Nat) : Bool :=
  decide (0xF0 ≤ b0 ∧ b0 ≤ 0xF4 ∧ 0x80 ≤ b1 ∧ b1 < 0xC0 ∧ 0x80 ≤ b2 ∧ b2 < 0xC0 ∧ 0x80 ≤ b3 ∧ b3 < 0xC0 ∧ (b0 = 0xF0 → 0x90 ≤ b1) ∧ (b0 = 0xF4 → b1 < 0x90))
def decodeChars : List Nat → Option (List Nat)
  | [] => some []
  | b0 :: rest =>
      if b0 < 0x80 then (decodeChars rest).map (b0 :: ·)
      else match rest with
      | b1 :: t1 => if valid2 b0 b1 then (decodeChars t1).map (((b0 - 0xC0) * 64 + (b1 - 0x80)) :: ·)
        else match t1 with
        | b2 :: t2 => if valid3 b0 b1 b2 then (decodeChars t2).map (((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) :: ·)
          else match t2 with
          | b3 :: t3 => if valid4 b0 b1 b2 b3 then
              (decodeChars t3).map (((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) :: ·)
            else none
          | [] => none
        | [] => none
      | [] => none
private theorem enc_v2 (b0 b1 : Nat) (h : valid2 b0 b1 = true) :
    encodeScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) = [b0, b1] ∧ isUnicodeScalar ((b0 - 0xC0) * 64 + (b1 - 0x80)) := by
  simp only [valid2, decide_eq_true_eq] at h; unfold encodeScalar
  have ⟨h1, h2⟩ : ¬((b0 - 0xC0) * 64 + (b1 - 0x80) < 0x80) ∧ (b0 - 0xC0) * 64 + (b1 - 0x80) < 0x800 := by omega
  have ⟨e1, e2⟩ : 0xC0 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) / 64 = b0 ∧ 0x80 + ((b0 - 0xC0) * 64 + (b1 - 0x80)) % 64 = b1 := by omega
  exact ⟨by simp only [h1, h2, ↓reduceIte, e1, e2], ⟨by omega, by omega⟩⟩
private theorem enc_v3 (b0 b1 b2 : Nat) (h : valid3 b0 b1 b2 = true) :
    encodeScalar ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) = [b0, b1, b2] ∧
    isUnicodeScalar ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) := by
  simp only [valid3, decide_eq_true_eq] at h; unfold encodeScalar
  have ⟨h1, h2, h3⟩ : ¬((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x80) ∧ ¬((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x800) ∧ (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80) < 0x10000 := by omega
  have ⟨e1, e2, e3⟩ : 0xE0 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) / 4096 = b0 ∧ 0x80 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) / 64 % 64 = b1 ∧ 0x80 + ((b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80)) % 64 = b2 := by omega
  exact ⟨by simp only [h1, h2, h3, ↓reduceIte, e1, e2, e3], ⟨by omega, by omega⟩⟩
private theorem enc_v4 (b0 b1 b2 b3 : Nat) (h : valid4 b0 b1 b2 b3 = true) :
    encodeScalar ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) = [b0, b1, b2, b3] ∧
    isUnicodeScalar ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) := by
  simp only [valid4, decide_eq_true_eq] at h; unfold encodeScalar
  have ⟨h1, h2, h3⟩ : ¬((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x80) ∧ ¬((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x800) ∧ ¬((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80) < 0x10000) := by omega
  have ⟨e1, e2, e3, e4⟩ : 0xF0 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 262144 = b0 ∧ 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 4096 % 64 = b1 ∧ 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) / 64 % 64 = b2 ∧ 0x80 + ((b0 - 0xF0) * 262144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80)) % 64 = b3 := by omega
  exact ⟨by simp only [h1, h2, h3, ↓reduceIte, e1, e2, e3, e4], ⟨by omega, by omega⟩⟩
theorem decode_encode_scalar_cons (cp : Nat) (rest : List Nat) (h : isUnicodeScalar cp) :
    decodeChars (encodeScalar cp ++ rest) = (decodeChars rest).map (cp :: ·) := by
  rcases h with ⟨hmax, hsurr⟩; unfold encodeScalar
  by_cases h1 : cp < 0x80
  · simp only [h1, ↓reduceIte, List.singleton_append]; conv => lhs; unfold decodeChars
    simp [h1]
  · by_cases h2 : cp < 0x800
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append]; conv => lhs; unfold decodeChars
      have ha : ¬(0xC0 + cp / 64 < 0x80) := by omega
      have hb : valid2 (0xC0 + cp / 64) (0x80 + cp % 64) = true := by simp [valid2]; omega
      have hv : cp / 64 * 64 + cp % 64 = cp := by omega
      simp [ha, hb, hv]
    · by_cases h3 : cp < 0x10000
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]; conv => lhs; unfold decodeChars
        have ha : ¬(0xE0 + cp / 4096 < 0x80) := by omega
        have hb : valid2 (0xE0 + cp / 4096) (0x80 + cp / 64 % 64) = false := by simp [valid2]; omega
        have hc : valid3 (0xE0 + cp / 4096) (0x80 + cp / 64 % 64) (0x80 + cp % 64) = true := by simp [valid3]; omega
        have hv : cp / 4096 * 4096 + cp / 64 % 64 * 64 + cp % 64 = cp := by omega
        simp [ha, hb, hc, hv]
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append]; conv => lhs; unfold decodeChars
        have ha : ¬(0xF0 + cp / 262144 < 0x80) := by omega
        have hb : valid2 (0xF0 + cp / 262144) (0x80 + cp / 4096 % 64) = false := by simp [valid2]; omega
        have hc : valid3 (0xF0 + cp / 262144) (0x80 + cp / 4096 % 64) (0x80 + cp / 64 % 64) = false := by simp [valid3]; omega
        have hd : valid4 (0xF0 + cp / 262144) (0x80 + cp / 4096 % 64) (0x80 + cp / 64 % 64) (0x80 + cp % 64) = true := by simp [valid4]; omega
        have hv : cp / 262144 * 262144 + cp / 4096 % 64 * 4096 + cp / 64 % 64 * 64 + cp % 64 = cp := by omega
        simp [ha, hb, hc, hd, hv]
theorem decode_encode_roundtrip (cs : List Nat) (h : ∀ c ∈ cs, isUnicodeScalar c) : decodeChars (encodeUtf8 cs) = some cs := by
  induction cs with | nil => rfl | cons c cs ih =>
      simp only [encodeUtf8, List.flatMap_cons]
      rw [decode_encode_scalar_cons c _ (h c (List.mem_cons_self ..)), ← encodeUtf8, ih fun x hx => h x (List.mem_cons_of_mem c hx)]; rfl
theorem encode_decode_roundtrip : ∀ (bs cs : List Nat), decodeChars bs = some cs →
    encodeUtf8 cs = bs ∧ ∀ c ∈ cs, isUnicodeScalar c
  | [], cs, h => by simp only [decodeChars, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | b0 :: rest, cs, h => by
      unfold decodeChars at h; by_cases h1 : b0 < 0x80
      · simp only [h1, ↓reduceIte, Option.map_eq_some_iff] at h; rcases h with ⟨t, ht, rfl⟩
        have ⟨he, hs⟩ := encode_decode_roundtrip rest t ht
        refine ⟨?_, fun c hc => by rcases List.mem_cons.mp hc with rfl | hm; exact ⟨by omega, by omega⟩; exact hs c hm⟩
        simp only [encodeUtf8, List.flatMap_cons, encodeScalar, h1, ↓reduceIte, List.singleton_append]; exact congrArg (b0 :: ·) he
      · simp only [h1, ↓reduceIte] at h
        match rest with | [] => cases h | b1 :: t1 => cases hv2 : valid2 b0 b1 with
          | true =>
            simp only [hv2, ↓reduceIte, Option.map_eq_some_iff] at h; rcases h with ⟨t, ht, rfl⟩
            have ⟨he, hs⟩ := encode_decode_roundtrip t1 t ht; have ⟨hcp, hsc⟩ := enc_v2 b0 b1 hv2
            refine ⟨?_, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hsc) (hs c)⟩
            simp only [encodeUtf8, List.flatMap_cons, hcp, List.cons_append, List.nil_append]; rw [← encodeUtf8, he]
          | false =>
            simp only [hv2, Bool.false_eq_true, ↓reduceIte] at h
            match t1 with | [] => cases h | b2 :: t2 => cases hv3 : valid3 b0 b1 b2 with
              | true =>
                simp only [hv3, ↓reduceIte, Option.map_eq_some_iff] at h; rcases h with ⟨t, ht, rfl⟩
                have ⟨he, hs⟩ := encode_decode_roundtrip t2 t ht; have ⟨hcp, hsc⟩ := enc_v3 b0 b1 b2 hv3
                refine ⟨?_, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hsc) (hs c)⟩
                simp only [encodeUtf8, List.flatMap_cons, hcp, List.cons_append, List.nil_append]; rw [← encodeUtf8, he]
              | false =>
                simp only [hv3, Bool.false_eq_true, ↓reduceIte] at h
                match t2 with | [] => cases h | b3 :: t3 => cases hv4 : valid4 b0 b1 b2 b3 with
                  | false => simp [hv4] at h
                  | true =>
                    simp only [hv4, ↓reduceIte, Option.map_eq_some_iff] at h; rcases h with ⟨t, ht, rfl⟩
                    have ⟨he, hs⟩ := encode_decode_roundtrip t3 t ht; have ⟨hcp, hsc⟩ := enc_v4 b0 b1 b2 b3 hv4
                    refine ⟨?_, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hsc) (hs c)⟩
                    simp only [encodeUtf8, List.flatMap_cons, hcp, List.cons_append, List.nil_append]; rw [← encodeUtf8, he]
theorem chars_utf8_bijection (bs cs : List Nat) :
    (decodeChars bs = some cs ↔ encodeUtf8 cs = bs ∧ ∀ c ∈ cs, isUnicodeScalar c) :=
  ⟨encode_decode_roundtrip bs cs, fun ⟨heq, hsc⟩ => heq ▸ decode_encode_roundtrip cs hsc⟩
theorem ascii_utf8_chars_identity (bs : List Nat) (h : isAsciiSeq bs = true) :
    decodeChars bs = some bs ∧ encodeUtf8 bs = bs := by
  have henc : encodeUtf8 bs = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
        have hb : b < 128 := by simpa [isAsciiScalar] using List.all_eq_true.mp h b (List.mem_cons_self ..)
        simp only [encodeUtf8, List.flatMap_cons, encodeScalar, hb, ↓reduceIte, List.singleton_append]
        exact congrArg (b :: ·) (ih (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_cons_of_mem b hx)))
  have hsc : ∀ c ∈ bs, isUnicodeScalar c := fun c hc => by
    have hlt : c < 128 := by simpa [isAsciiScalar] using List.all_eq_true.mp h c hc
    exact ⟨by omega, by omega⟩
  have hdec : decodeChars bs = some bs := by have hr := decode_encode_roundtrip bs hsc; rwa [henc] at hr
  exact ⟨hdec, henc⟩

/-! ## Part 4: Compile-Time Constant-Folding vs Runtime `PrimOp` Lowering Equivalence -/
inductive StrFacetOp where | strChars | strNfc | strNfd | strNfkc | strNfkd deriving DecidableEq
inductive FacetVal where | str (bytes : List Nat) | chars (scalars : List Nat) | err deriving DecidableEq
inductive FacetExpr where | lit (v : FacetVal) | var (id : Nat) | apply (op : StrFacetOp) (arg : FacetExpr)
def isNormOp : StrFacetOp → Bool | .strChars => false | _ => true
def evalFacet (T : NormTable) (fast : Bool) (op : StrFacetOp) : FacetVal → FacetVal
  | .str bs => match decodeChars bs with
      | none => .err
      | some cs => let run (f : NormForm) := if fast then normFast T f cs else norm T f cs
          match op with | .strChars => .chars cs | .strNfc => .str (encodeUtf8 (run .nfc)) | .strNfd => .str (encodeUtf8 (run .nfd)) | .strNfkc => .str (encodeUtf8 (run .nfkc)) | .strNfkd => .str (encodeUtf8 (run .nfkd))
  | _ => .err
def evalExpr (T : NormTable) (env : Nat → FacetVal) : FacetExpr → FacetVal | .lit v => v | .var id => env id | .apply op arg => evalFacet T true op (evalExpr T env arg)
def constFold (T : NormTable) : FacetExpr → FacetExpr | .lit v => .lit v | .var id => .var id | .apply op arg => match constFold T arg with
      | .lit v => .lit (evalFacet T false op v)
      | .apply innerOp innerArg => if op == innerOp && isNormOp op then .apply op innerArg else .apply op (.apply innerOp innerArg)
      | other => .apply op other
theorem norm_preserves_scalars (T : NormTable) (f : NormForm) (cs : List Nat)
    (h : ∀ c ∈ cs, isUnicodeScalar c) : ∀ y ∈ norm T f cs, isUnicodeScalar y := by
  have hord : ∀ compat, ∀ y ∈ canonOrder T.ccc (decompSeq T compat cs), isUnicodeScalar y :=
    fun compat y hy => decomp_seq_scalars T compat cs h y ((canon_order_mem T.ccc y _).mp hy)
  cases f; exact canon_compose_scalars T _ (hord false); exact hord false
  exact canon_compose_scalars T _ (hord true); exact hord true
theorem eval_const_eq_runtime (T : NormTable) (op : StrFacetOp) (v : FacetVal) :
    evalFacet T false op v = evalFacet T true op v := by
  cases v with | chars _ => rfl | err => rfl | str bs => simp only [evalFacet]; cases decodeChars bs with | none => rfl | some cs => cases op <;> simp [norm_fast_path_eq]
theorem runtime_norm_op_idemp (T : NormTable) (op : StrFacetOp) (v : FacetVal) (hop : isNormOp op = true) :
    evalFacet T true op (evalFacet T true op v) = evalFacet T true op v := by
  rw [← eval_const_eq_runtime, ← eval_const_eq_runtime]
  cases v with | chars _ => rfl | err => rfl | str bs =>
      simp only [evalFacet, Bool.false_eq_true, ↓reduceIte]; cases hdec : decodeChars bs with
      | none => rfl
      | some cs =>
          have hsc := (encode_decode_roundtrip bs cs hdec).2
          cases op with | strChars => cases hop | strNfc => simp only [decode_encode_roundtrip _ (norm_preserves_scalars T .nfc cs hsc), nfc_idemp] | strNfd => simp only [decode_encode_roundtrip _ (norm_preserves_scalars T .nfd cs hsc), nfd_idemp] | strNfkc => simp only [decode_encode_roundtrip _ (norm_preserves_scalars T .nfkc cs hsc), nfkc_idemp] | strNfkd => simp only [decode_encode_roundtrip _ (norm_preserves_scalars T .nfkd cs hsc), nfkd_idemp]
theorem const_fold_sound (T : NormTable) (env : Nat → FacetVal) (e : FacetExpr) :
    evalExpr T env (constFold T e) = evalExpr T env e := by
  induction e with | lit _ => rfl | var _ => rfl | apply op arg ih =>
      simp only [evalExpr, constFold]; rw [← ih]
      cases constFold T arg with | lit _ => simp [evalExpr, eval_const_eq_runtime] | var _ => rfl | apply innerOp innerArg =>
          by_cases hcond : (op == innerOp && isNormOp op) = true
          · simp only [hcond, ↓reduceIte, evalExpr]; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨rfl, hop⟩; exact (runtime_norm_op_idemp T op _ hop).symm
          · simp [hcond, evalExpr]
theorem const_fold_ascii_nop (T : NormTable) (op : StrFacetOp) (bs : List Nat)
    (hop : isNormOp op = true) (hasc : isAsciiSeq bs = true) :
    constFold T (.apply op (.lit (.str bs))) = .lit (.str bs) := by
  have ⟨hdec, henc⟩ := ascii_utf8_chars_identity bs hasc; simp only [constFold, evalFacet, hdec]
  cases op with | strChars => cases hop | strNfc => simp [norm_ascii_identity T .nfc bs hasc, henc] | strNfd => simp [norm_ascii_identity T .nfd bs hasc, henc] | strNfkc => simp [norm_ascii_identity T .nfkc bs hasc, henc] | strNfkd => simp [norm_ascii_identity T .nfkd bs hasc, henc]

/-! ## Axiom Guards (Zero Custom Axioms, Zero `sorryAx`) -/
#print axioms ZedVerify.ReadFacetUnicodeNormSound.decomp_seq_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.canon_order_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.canon_order_decomp_compose
#print axioms ZedVerify.ReadFacetUnicodeNormSound.nfd_of_nfc
#print axioms ZedVerify.ReadFacetUnicodeNormSound.nfkd_of_nfkc
#print axioms ZedVerify.ReadFacetUnicodeNormSound.nfd_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.nfkd_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.nfc_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.nfkc_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.norm_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.decomp_seq_ascii
#print axioms ZedVerify.ReadFacetUnicodeNormSound.canon_order_ascii
#print axioms ZedVerify.ReadFacetUnicodeNormSound.canon_compose_ascii
#print axioms ZedVerify.ReadFacetUnicodeNormSound.norm_ascii_identity
#print axioms ZedVerify.ReadFacetUnicodeNormSound.norm_fast_path_eq
#print axioms ZedVerify.ReadFacetUnicodeNormSound.ascii_fast_path_zero_alloc
#print axioms ZedVerify.ReadFacetUnicodeNormSound.decode_encode_scalar_cons
#print axioms ZedVerify.ReadFacetUnicodeNormSound.decode_encode_roundtrip
#print axioms ZedVerify.ReadFacetUnicodeNormSound.encode_decode_roundtrip
#print axioms ZedVerify.ReadFacetUnicodeNormSound.chars_utf8_bijection
#print axioms ZedVerify.ReadFacetUnicodeNormSound.ascii_utf8_chars_identity
#print axioms ZedVerify.ReadFacetUnicodeNormSound.norm_preserves_scalars
#print axioms ZedVerify.ReadFacetUnicodeNormSound.eval_const_eq_runtime
#print axioms ZedVerify.ReadFacetUnicodeNormSound.runtime_norm_op_idemp
#print axioms ZedVerify.ReadFacetUnicodeNormSound.const_fold_sound
#print axioms ZedVerify.ReadFacetUnicodeNormSound.const_fold_ascii_nop
end ZedVerify.ReadFacetUnicodeNormSound
