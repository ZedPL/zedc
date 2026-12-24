set_option autoImplicit false
namespace ZedVerify.SelfhostExportDigestSound
structure ExportSig where
  name : Nat
  kind : Nat
  sigHash : Nat
  deriving DecidableEq, Repr
def sigLt (a b : ExportSig) : Prop :=
  a.name < b.name ∨ (a.name = b.name ∧ (a.kind < b.kind ∨ (a.kind = b.kind ∧ a.sigHash < b.sigHash)))
def sigLe (a b : ExportSig) : Prop := sigLt a b ∨ a = b
instance instDecidableSigLt (a b : ExportSig) : Decidable (sigLt a b) := inferInstanceAs (Decidable (_ ∨ (_ ∧ (_ ∨ (_ ∧ _)))))
instance instDecidableSigLe (a b : ExportSig) : Decidable (sigLe a b) := inferInstanceAs (Decidable (_ ∨ _))

private theorem sigLe_props (a b c : ExportSig) :
    (sigLe a b ∨ sigLe b a) ∧ (sigLe a b → sigLe b a → a = b) ∧ (sigLe a b → sigLe b c → sigLe a c) := by
  rcases a with ⟨n1, k1, h1⟩; rcases b with ⟨n2, k2, h2⟩; rcases c with ⟨n3, k3, h3⟩
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [sigLe, sigLt, ExportSig.mk.injEq]; omega)

def insertSig (x : ExportSig) : List ExportSig → List ExportSig
  | [] => [x] | y :: ys => if sigLe x y then x :: y :: ys else y :: insertSig x ys
def sortSigs : List ExportSig → List ExportSig | [] => [] | x :: xs => insertSig x (sortSigs xs)
inductive SortedSigs : List ExportSig → Prop where
  | nil : SortedSigs [] | single (x : ExportSig) : SortedSigs [x]
  | cons {x y : ExportSig} {ys : List ExportSig} : sigLe x y → SortedSigs (y :: ys) → SortedSigs (x :: y :: ys)

private theorem insertSig_comm (x y : ExportSig) (xs : List ExportSig) :
    insertSig x (insertSig y xs) = insertSig y (insertSig x xs) := by
  have hPair : ∀ rest, (if sigLe x y then x :: y :: rest else y :: x :: rest) =
      (if sigLe y x then y :: x :: rest else x :: y :: rest) := by
    intro rest; by_cases hxy : sigLe x y <;> by_cases hyx : sigLe y x
    · have h := (sigLe_props x y x).2.1 hxy hyx; subst h; simp [hxy]
    · simp [hxy, hyx]
    · simp [hxy, hyx]
    · exact ((sigLe_props x y x).1.elim hxy hyx).elim
  induction xs with
  | nil => simpa [insertSig] using hPair []
  | cons z zs ih =>
    simp only [insertSig]; by_cases hxz : sigLe x z <;> by_cases hyz : sigLe y z
    · simp only [hxz, hyz, ↓reduceIte, insertSig]; exact hPair (z :: zs)
    · have hnyx : ¬ sigLe y x := fun hyx => hyz ((sigLe_props y x z).2.2 hyx hxz); simp [hxz, hyz, insertSig, hnyx]
    · have hnxy : ¬ sigLe x y := fun hxy => hxz ((sigLe_props x y z).2.2 hxy hyz); simp [hxz, hyz, insertSig, hnxy]
    · simp only [hxz, hyz, ↓reduceIte, insertSig, ih]

/-- Theorem 11: `sortSigs` returns a canonically `SortedSigs` permutation, is idempotent, and is permutation-invariant. -/
theorem sortSigs_canonical_perm :
    (∀ xs, SortedSigs (sortSigs xs)) ∧ (∀ xs : List ExportSig, xs.Perm (sortSigs xs)) ∧
    (∀ xs ys, xs.Perm ys → sortSigs xs = sortSigs ys) ∧ (∀ xs, sortSigs (sortSigs xs) = sortSigs xs) := by
  have hInsSorted : ∀ x xs, SortedSigs xs → SortedSigs (insertSig x xs) := by
    intro x xs h; induction h with
    | nil => exact SortedSigs.single x
    | single y =>
      simp only [insertSig]; by_cases hxy : sigLe x y
      · simp only [hxy, ↓reduceIte]; exact SortedSigs.cons hxy (SortedSigs.single y)
      · simp only [hxy, ↓reduceIte]; exact SortedSigs.cons ((sigLe_props x y x).1.elim (fun h => (hxy h).elim) id) (SortedSigs.single x)
    | @cons y z zs hyz hzs ih =>
      simp only [insertSig]; by_cases hxy : sigLe x y
      · simp only [hxy, ↓reduceIte]; exact SortedSigs.cons hxy (SortedSigs.cons hyz hzs)
      · simp only [hxy, ↓reduceIte]; have hyx : sigLe y x := (sigLe_props x y x).1.elim (fun h => (hxy h).elim) id
        by_cases hxz : sigLe x z <;> (simp only [insertSig, hxz, ↓reduceIte] at ih ⊢; first | exact SortedSigs.cons hyx ih | exact SortedSigs.cons hyz ih)
  have hInsPerm : ∀ x xs, (x :: xs).Perm (insertSig x xs) := by
    intro x xs; induction xs with
    | nil => exact List.Perm.refl [x]
    | cons y ys ih =>
      simp only [insertSig]; by_cases hxy : sigLe x y
      · simp only [hxy, ↓reduceIte]; exact List.Perm.refl _
      · simp only [hxy, ↓reduceIte]; exact (List.Perm.swap y x ys).trans (List.Perm.cons y ih)
  have hPermEq : ∀ xs ys, xs.Perm ys → sortSigs xs = sortSigs ys := by
    intro xs ys h; induction h with
    | nil => rfl | cons _ _ ih => simp only [sortSigs, ih] | swap _ _ _ => simp only [sortSigs, insertSig_comm] | trans _ _ i1 i2 => exact i1.trans i2
  have hSortPerm : ∀ xs : List ExportSig, xs.Perm (sortSigs xs) := by
    intro xs; induction xs with
    | nil => exact List.Perm.nil | cons x rest ih => exact (List.Perm.cons x ih).trans (hInsPerm x (sortSigs rest))
  refine ⟨fun xs => ?_, hSortPerm, hPermEq, fun xs => (hPermEq _ _ (hSortPerm xs)).symm⟩
  induction xs with | nil => exact SortedSigs.nil | cons x rest ih => exact hInsSorted x (sortSigs rest) ih
/-- info: 'ZedVerify.SelfhostExportDigestSound.sortSigs_canonical_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostExportDigestSound.sortSigs_canonical_perm

structure TopDecl where
  isPublic : Bool
  sig : ExportSig
  privateBodyHash : Nat
  deriving DecidableEq, Repr
def publicExports (decls : List TopDecl) : List ExportSig := (decls.filter (fun d => d.isPublic)).map (fun d => d.sig)
def canonicalExports (decls : List TopDecl) : List ExportSig := sortSigs (publicExports decls)
def moduleExportDigest (hashStep : Nat → ExportSig → Nat) (domainInit : Nat → Nat) (decls : List TopDecl) : Nat :=
  let canon := canonicalExports decls
  canon.foldl hashStep (domainInit canon.length)

/-- Theorem 12: Private-helper additions/deletions, body edits, and declaration permutations preserve `canonicalExports`. -/
theorem exports_private_perm_inv :
    (∀ privPre decls privPost : List TopDecl, (∀ d ∈ privPre, d.isPublic = false) → (∀ d ∈ privPost, d.isPublic = false) →
      publicExports (privPre ++ decls ++ privPost) = publicExports decls) ∧
    (∀ decls : List TopDecl, ∀ f : Nat → Nat,
      publicExports (decls.map (fun d => { d with privateBodyHash := f d.privateBodyHash })) = publicExports decls) ∧
    (∀ m₁ m₂ : List TopDecl, m₁.Perm m₂ → canonicalExports m₁ = canonicalExports m₂) := by
  have hFiltPriv : ∀ xs : List TopDecl, (∀ d ∈ xs, d.isPublic = false) → xs.filter (fun d => d.isPublic) = [] := by
    intro xs h; induction xs with
    | nil => rfl
    | cons d rest ih => simp only [List.filter_cons, h d (List.mem_cons_self ..)]; exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
  refine ⟨fun pre decls post hPre hPost => by simp [publicExports, List.filter_append, hFiltPriv pre hPre, hFiltPriv post hPost], ?_, ?_⟩
  · intro decls f; induction decls with
    | nil => rfl
    | cons d rest ih => simp only [publicExports, List.map_cons, List.filter_cons] at ih ⊢; cases d.isPublic <;> simp [ih]
  · intro m₁ m₂ hp; exact sortSigs_canonical_perm.2.2.1 _ _ (show (publicExports m₁).Perm (publicExports m₂) from (hp.filter (fun d : TopDecl => d.isPublic)).map (fun d : TopDecl => d.sig))
/-- info: 'ZedVerify.SelfhostExportDigestSound.exports_private_perm_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostExportDigestSound.exports_private_perm_inv

/-- Theorem 13: Export-hash interface cutoff invariance — identical sorted public exports yield bit-identical digests & cutoff. -/
theorem exportDigest_cutoff_inv (hashStep : Nat → ExportSig → Nat) (domainInit : Nat → Nat) :
    (∀ m₁ m₂, canonicalExports m₁ = canonicalExports m₂ →
      moduleExportDigest hashStep domainInit m₁ = moduleExportDigest hashStep domainInit m₂) ∧
    (∀ m₁ m₂, (publicExports m₁).Perm (publicExports m₂) →
      moduleExportDigest hashStep domainInit m₁ = moduleExportDigest hashStep domainInit m₂) ∧
    (∀ {Out : Type} (compileDep : Nat → Out) (m₁ m₂ : List TopDecl), (publicExports m₁).Perm (publicExports m₂) →
      compileDep (moduleExportDigest hashStep domainInit m₁) = compileDep (moduleExportDigest hashStep domainInit m₂)) := by
  refine ⟨fun m₁ m₂ h => by simp only [moduleExportDigest, h], ?_, ?_⟩
  · intro m₁ m₂ hp; simp only [moduleExportDigest, canonicalExports, sortSigs_canonical_perm.2.2.1 _ _ hp]
  · intro _ compileDep m₁ m₂ hp; exact congrArg compileDep (by simp only [moduleExportDigest, canonicalExports, sortSigs_canonical_perm.2.2.1 _ _ hp])
/-- info: 'ZedVerify.SelfhostExportDigestSound.exportDigest_cutoff_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostExportDigestSound.exportDigest_cutoff_inv

/-- Theorem 14: Collision-free interface sensitivity — distinct canonical public export surfaces yield distinct digests. -/
theorem exportDigest_sensitive (hashStep : Nat → ExportSig → Nat) (domainInit : Nat → Nat)
    (hStepInj : ∀ a₁ s₁ a₂ s₂, hashStep a₁ s₁ = hashStep a₂ s₂ → a₁ = a₂ ∧ s₁ = s₂)
    (hInitSep : ∀ n a s, domainInit n ≠ hashStep a s)
    (m₁ m₂ : List TopDecl) (hDiff : canonicalExports m₁ ≠ canonicalExports m₂) :
    moduleExportDigest hashStep domainInit m₁ ≠ moduleExportDigest hashStep domainInit m₂ := by
  have hFoldrInj : ∀ (xs ys : List ExportSig) n₁ n₂,
      xs.foldr (fun s a => hashStep a s) (domainInit n₁) = ys.foldr (fun s a => hashStep a s) (domainInit n₂) → xs = ys := by
    intro xs; induction xs with
    | nil =>
      intro ys n₁ n₂ heq; cases ys with | nil => rfl | cons y _ => exact (hInitSep n₁ _ y heq).elim
    | cons x xs' ih =>
      intro ys n₁ n₂ heq; cases ys with
      | nil => exact (hInitSep n₂ _ x heq.symm).elim
      | cons y ys' => have ⟨hacc, hxy⟩ := hStepInj _ _ _ _ heq; rw [ih ys' n₁ n₂ hacc, hxy]
  intro hEq; simp only [moduleExportDigest] at hEq
  rw [← List.foldr_reverse (f := fun s a => hashStep a s), ← List.foldr_reverse (f := fun s a => hashStep a s)] at hEq
  exact hDiff (List.reverse_inj.mp (hFoldrInj _ _ _ _ hEq))
/-- info: 'ZedVerify.SelfhostExportDigestSound.exportDigest_sensitive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.SelfhostExportDigestSound.exportDigest_sensitive

end ZedVerify.SelfhostExportDigestSound
