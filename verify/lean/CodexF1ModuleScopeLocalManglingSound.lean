/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex F1 Module-Qualified `local` Symbol Mangling & Selective Import Filtering
  (`zed/selfhost/zedc_full/workspace_link.zed`,
   `zed/selfhost/zedc_full/workspace_link_scope.zed`,
   `zed/selfhost/driver/unit_link_ufcs.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexF1ModuleScopeLocalManglingSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Module-Qualified Mangling Injectivity (`zm<mod_idx>__<name>`)**:
       - Concrete decimal encoding (`natToDec`) produces non-empty ASCII digit strings
         containing no `'_'` delimiter characters and is strictly injective on `Nat`.
       - Prefixing `modPrefix m ++ nm` (`"zm" ++ natToDec m ++ "__" ++ nm`) is
         unconditionally injective on `(Nat × String)`: distinct `(modIdx, symName)`
         pairs NEVER collide, even when two modules define identically named `local`
         helpers (e.g., `helper`) or when one name starts with digits/underscores.
       - For reserved-prefix-free user identifiers (`isSurfaceIdent`, not starting with
         `"zm"`), mangled symbols (`!isEntry || vis = .local`) are strictly disjoint from
         unmangled entry-module public entrypoints (e.g., `main`), yielding global
         workspace-wide injectivity across all modules and visibilities.

    2. **Public Export Map Isolation (`recordTopDecl`, `collectPubEx`)**:
       - Mirrors `record_top_decl` and `collect_module_decl_maps` in
         `zed/selfhost/zedc_full/workspace_link.zed`: `own` records every top-level
         declaration (`local` and `pub`), while `pubEx` records ONLY `vis = .pub`.
       - Private (`local`) declarations are strictly absent from `pubEx`.

    3. **Selective Import Filtering & Qualified Alias Access (`resolveSelectiveList`, `resolveQualified`)**:
       - Mirrors `resolve_selective_names` in `workspace_link.zed`: selective imports
         `import targetMod.{s1, s2, ...}` check `wsExports targetMod`, failing closed on
         missing/private (`local`) symbols (`.unresolvedImport`) and conflicting duplicate
         imports from distinct modules (`.ambiguousImport`), while remaining idempotent
         for identical targets.
       - Unimported `pub` symbols from dependency modules never enter the caller's
         selective import table (`resolveSelective_blocks_unimported_pub`).
       - Qualified alias accesses (`alias.sym`) fail closed on `local` symbols
         (`.unresolvedQualified`).
       - Zero Cross-Module `local` Leakage: no module `mA ≠ mB` can resolve any `local`
         declaration of `mB` via unqualified lookup, selective import, or qualified alias.

    4. **Flat Linked Program Collision-Freedom & Semantic Evaluation Preservation**:
       - Linking all modules of a well-formed workspace into a flat symbol table produces
         a strictly duplicate-free (`List.Nodup`) key list (zero cross-module collisions).
       - Unqualified evaluation of a module's own `local` or `pub` declaration in the
         flat linked table yields its exact bound value, unaffected by identically named
         `local` or `pub` declarations in any other module.
       - Unqualified evaluation of a selectively imported `pub` declaration yields the
         exact bound value of the imported dependency symbol.

    5. **Master Composition & Six Constructive Negative-Control Counterexamples**:
       - Master theorem uniting injectivity, `Nodup` linked symbol table, zero `local`
         leakage, unimported `pub` blocking, and exact evaluation preservation.
       - Six negative controls proving what breaks when mangling, selective filtering,
         visibility checks, ambiguity checks, or the `"__"` delimiter are omitted.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexF1ModuleScopeLocalManglingSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/CodexF1ModuleScopeLocalManglingSound.lean
-/

namespace ZedVerify.CodexF1ModuleScopeLocalManglingSound

/-! ============================================================================
    Part 1: Core Identifiers, Decimal Encoding, and Module-Qualified Mangling
    ============================================================================ -/

/-- Visibility of a top-level declaration in a Zed module. -/
inductive Visibility where
  | pub
  | local
  deriving DecidableEq, Repr

/-- ASCII decimal digit character for `d < 10`. -/
def digitChar (d : Nat) : Char :=
  match d with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

theorem digitChar_ne_underscore (d : Nat) : digitChar d ≠ '_' := by
  unfold digitChar
  split <;> decide

theorem digitChar_inj {a b : Nat} (ha : a < 10) (hb : b < 10)
    (h : digitChar a = digitChar b) : a = b := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
             a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨
             b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | exact absurd h (by decide)

/-- Least-significant-digit-first decimal encoding of a natural number. -/
def natToDecRev (n : Nat) : List Char :=
  if h : n < 10 then
    [digitChar n]
  else
    digitChar (n % 10) :: natToDecRev (n / 10)
termination_by n
decreasing_by
  omega

/-- Canonical most-significant-digit-first decimal encoding of a natural number. -/
def natToDec (n : Nat) : List Char :=
  (natToDecRev n).reverse

theorem natToDecRev_ne_nil (n : Nat) : natToDecRev n ≠ [] := by
  unfold natToDecRev
  split <;> simp

theorem natToDecRev_no_underscore (n : Nat) : ∀ c ∈ natToDecRev n, c ≠ '_' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natToDecRev
    split
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      exact digitChar_ne_underscore n
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · exact digitChar_ne_underscore (n % 10)
      · exact ih (n / 10) (by omega) c hmem

theorem natToDec_no_underscore (n : Nat) : ∀ c ∈ natToDec n, c ≠ '_' := by
  intro c hc
  unfold natToDec at hc
  rw [List.mem_reverse] at hc
  exact natToDecRev_no_underscore n c hc

theorem natToDecRev_inj : ∀ m n : Nat, natToDecRev m = natToDecRev n → m = n := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro n heq
    rw [natToDecRev.eq_def m, natToDecRev.eq_def n] at heq
    split at heq
    · rename_i hm
      split at heq
      · rename_i hn
        have hch : digitChar m = digitChar n := by
          injection heq
        exact digitChar_inj hm hn hch
      · rename_i hn
        have hnil : [] = natToDecRev (n / 10) := by
          injection heq
        exact absurd hnil.symm (natToDecRev_ne_nil (n / 10))
    · rename_i hm
      split at heq
      · rename_i hn
        have hnil : natToDecRev (m / 10) = [] := by
          injection heq
        exact absurd hnil (natToDecRev_ne_nil (m / 10))
      · rename_i hn
        have hch : digitChar (m % 10) = digitChar (n % 10) := by
          injection heq
        have htl : natToDecRev (m / 10) = natToDecRev (n / 10) := by
          injection heq
        have hmod : m % 10 = n % 10 :=
          digitChar_inj (Nat.mod_lt m (by omega)) (Nat.mod_lt n (by omega)) hch
        have hdiv : m / 10 = n / 10 :=
          ih (m / 10) (by omega) (n / 10) htl
        omega

/-- **Theorem 1 (`natToDec_injective`)**:
    Canonical decimal encoding of module indices is strictly injective. -/
theorem natToDec_injective {m n : Nat} (h : natToDec m = natToDec n) : m = n := by
  unfold natToDec at h
  have hrev : natToDecRev m = natToDecRev n := by
    have h2 := congrArg List.reverse h
    simpa using h2
  exact natToDecRev_inj m n hrev

/-- Delimiter-separation lemma: if neither `xs` nor `ys` contains `sep`,
    then `xs ++ sep :: r1 = ys ++ sep :: r2` forces `xs = ys ∧ r1 = r2`. -/
theorem list_append_sep_inj {α : Type} {sep : α} :
    ∀ {xs ys r1 r2 : List α},
      (∀ x ∈ xs, x ≠ sep) →
      (∀ y ∈ ys, y ≠ sep) →
      xs ++ sep :: r1 = ys ++ sep :: r2 →
      xs = ys ∧ r1 = r2
  | [], [], _, _, _, _, h => by
      injection h with _ htl
      exact ⟨rfl, htl⟩
  | [], y :: ys, _, _, _, hy, h => by
      injection h with hhd _
      exact absurd hhd.symm (hy y (List.mem_cons_self ..))
  | x :: xs, [], _, _, hx, _, h => by
      injection h with hhd _
      exact absurd hhd (hx x (List.mem_cons_self ..))
  | x :: xs, y :: ys, r1, r2, hx, hy, h => by
      injection h with hhd htl
      have hx' : ∀ a ∈ xs, a ≠ sep := fun a ha => hx a (List.mem_cons_of_mem x ha)
      have hy' : ∀ b ∈ ys, b ≠ sep := fun b hb => hy b (List.mem_cons_of_mem y hb)
      have ⟨hxy, hr⟩ := list_append_sep_inj hx' hy' htl
      exact ⟨by rw [hhd, hxy], hr⟩

/-- Character-level module prefix `"zm" ++ natToDec modIdx ++ "__"` mirroring
    `pfx = "zm" ++ diag_int_dec(mod_idx) ++ "__"` in `workspace_link.zed`. -/
def modPrefixChars (modIdx : Nat) : List Char :=
  ['z', 'm'] ++ natToDec modIdx ++ ['_', '_']

/-- Module-qualified mangled identifier (`"zm<modIdx>__<nm>"`). -/
def manglePrefixed (modIdx : Nat) (nm : String) : String :=
  String.ofList (modPrefixChars modIdx ++ nm.toList)

/-- Exact mirror of `record_top_decl` in `zed/selfhost/zedc_full/workspace_link.zed`:
    Non-entry modules mangle ALL top-level declarations (`local` and `pub`);
    the entry module mangles its `local` declarations while keeping `pub` entrypoints unmangled. -/
def mangleDeclName (modIdx : Nat) (isEntry : Bool) (vis : Visibility) (nm : String) : String :=
  if !isEntry || vis == .local then manglePrefixed modIdx nm else nm

/-- Surface user identifier discipline: user-written identifiers do not begin with
    the reserved compiler mangling prefix `"zm"`. -/
def isSurfaceIdent (nm : String) : Prop :=
  match nm.toList with
  | 'z' :: 'm' :: _ => False
  | _ => True

theorem manglePrefixed_starts_with_zm (modIdx : Nat) (nm : String) :
    ∃ rest, (manglePrefixed modIdx nm).toList = 'z' :: 'm' :: rest := by
  refine ⟨natToDec modIdx ++ '_' :: '_' :: nm.toList, ?_⟩
  simp [manglePrefixed, modPrefixChars, String.toList_ofList, List.append_assoc]

/-- **Theorem 2 (`manglePrefixed_injective`)**:
    Module-qualified mangling `"zm<modIdx>__<nm>"` is unconditionally injective on `(Nat × String)`. -/
theorem manglePrefixed_injective {m1 m2 : Nat} {n1 n2 : String}
    (h : manglePrefixed m1 n1 = manglePrefixed m2 n2) :
    m1 = m2 ∧ n1 = n2 := by
  have hl : (manglePrefixed m1 n1).toList = (manglePrefixed m2 n2).toList :=
    congrArg String.toList h
  simp only [manglePrefixed, modPrefixChars, String.toList_ofList, List.cons_append,
    List.nil_append, List.append_assoc] at hl
  injection hl with _ hl1
  injection hl1 with _ hl2
  have ⟨hdec, hrest⟩ := list_append_sep_inj
    (natToDec_no_underscore m1)
    (natToDec_no_underscore m2)
    hl2
  injection hrest with _ hnChars
  have hm : m1 = m2 := natToDec_injective hdec
  have hn : n1 = n2 := by
    have hstr := congrArg String.ofList hnChars
    simpa [String.ofList_toList] using hstr
  exact ⟨hm, hn⟩

/-- **Theorem 3 (`manglePrefixed_cross_module_disjoint`)**:
    Two distinct modules `m1 ≠ m2` can NEVER produce colliding mangled names, even when
    both define a `local` symbol with the exact same surface name `nm`. -/
theorem manglePrefixed_cross_module_disjoint {m1 m2 : Nat} {n1 n2 : String}
    (hne : m1 ≠ m2) :
    manglePrefixed m1 n1 ≠ manglePrefixed m2 n2 := by
  intro heq
  exact hne (manglePrefixed_injective heq).1

/-- **Theorem 4 (`manglePrefixed_disjoint_surface_ident`)**:
    No module-qualified mangled name can ever collide with an unmangled reserved-prefix-free
    surface identifier (such as an entry-module `pub` entrypoint). -/
theorem manglePrefixed_disjoint_surface_ident {modIdx : Nat} {n1 n2 : String}
    (hsurf : isSurfaceIdent n2) :
    manglePrefixed modIdx n1 ≠ n2 := by
  intro heq
  obtain ⟨rest, hzm⟩ := manglePrefixed_starts_with_zm modIdx n1
  rw [heq] at hzm
  unfold isSurfaceIdent at hsurf
  rw [hzm] at hsurf
  exact hsurf

/-- **Theorem 5 (`mangleDeclName_global_injective`)**:
    Across any workspace with a unique entry module and reserved-prefix-free surface
    identifiers, `mangleDeclName` is globally injective on `(modIdx, surfaceName)`. -/
theorem mangleDeclName_global_injective
    {m1 m2 : Nat} {e1 e2 : Bool} {v1 v2 : Visibility} {n1 n2 : String}
    (hEntryUniq : e1 = true → e2 = true → m1 = m2)
    (hs1 : isSurfaceIdent n1)
    (hs2 : isSurfaceIdent n2)
    (heq : mangleDeclName m1 e1 v1 n1 = mangleDeclName m2 e2 v2 n2) :
    m1 = m2 ∧ n1 = n2 := by
  unfold mangleDeclName at heq
  cases e1 <;> cases e2 <;> cases v1 <;> cases v2 <;> simp at heq
  · exact manglePrefixed_injective heq
  · exact manglePrefixed_injective heq
  · exact manglePrefixed_injective heq
  · exact manglePrefixed_injective heq
  · exact absurd heq (manglePrefixed_disjoint_surface_ident hs2)
  · exact manglePrefixed_injective heq
  · exact absurd heq (manglePrefixed_disjoint_surface_ident hs2)
  · exact manglePrefixed_injective heq
  · exact absurd heq.symm (manglePrefixed_disjoint_surface_ident hs1)
  · exact absurd heq.symm (manglePrefixed_disjoint_surface_ident hs1)
  · exact manglePrefixed_injective heq
  · exact manglePrefixed_injective heq
  · exact ⟨hEntryUniq rfl rfl, heq⟩
  · exact absurd heq.symm (manglePrefixed_disjoint_surface_ident hs1)
  · exact absurd heq (manglePrefixed_disjoint_surface_ident hs2)
  · exact manglePrefixed_injective heq

/-! ============================================================================
    Part 2: Operational Workspace Model, Export Maps, and Selective Imports
    ============================================================================ -/

/-- General list uniqueness helper: if `xs.map f` is `Nodup`, any two members of `xs`
    with equal `f`-image are equal. -/
theorem mem_eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {xs : List α} {a b : α},
      (xs.map f).Nodup → a ∈ xs → b ∈ xs → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, hnd, ha, hb, heq => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | haxs <;>
      rcases List.mem_cons.mp hb with rfl | hbxs
      · rfl
      · exact absurd (List.mem_map.mpr ⟨b, hbxs, heq.symm⟩) hnd.1
      · exact absurd (List.mem_map.mpr ⟨a, haxs, heq⟩) hnd.1
      · exact mem_eq_of_nodup_map hnd.2 haxs hbxs heq

theorem nodup_of_map_nodup {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.nodup_cons]
      refine ⟨fun hx => hnd.1 (List.mem_map.mpr ⟨x, hx, rfl⟩), nodup_of_map_nodup hnd.2⟩

/-- Simple association-list lookup (first-match semantics). -/
def lookupAssoc {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else lookupAssoc rest key

theorem lookupAssoc_mem {α β : Type} [DecidableEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β},
      lookupAssoc xs k = some v → (k, v) ∈ xs
  | [], _, _, h => by simp [lookupAssoc] at h
  | (k0, v0) :: rest, k, v, h => by
      simp only [lookupAssoc] at h
      split at h
      · rename_i heq
        injection h with hv
        subst heq; subst hv
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (lookupAssoc_mem h)

theorem lookupAssoc_eq_some_of_nodup {α β : Type} [DecidableEq α] :
    ∀ {xs : List (α × β)} {k : α} {v : β},
      (xs.map Prod.fst).Nodup →
      (k, v) ∈ xs →
      lookupAssoc xs k = some v
  | [], _, _, _, hmem => by cases hmem
  | (k0, v0) :: rest, k, v, hnd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with heq | htail
      · injection heq with hk hv
        subst hk; subst hv
        simp [lookupAssoc]
      · have hne : k0 ≠ k := by
          intro hk
          subst hk
          exact hnd.1 (List.mem_map.mpr ⟨(k0, v), htail, rfl⟩)
        simp [lookupAssoc, hne]
        exact lookupAssoc_eq_some_of_nodup hnd.2 htail

theorem lookupAssoc_none_of_not_mem_keys {α β : Type} [DecidableEq α] :
    ∀ {xs : List (α × β)} {k : α},
      k ∉ xs.map Prod.fst →
      lookupAssoc xs k = none
  | [], _, _ => rfl
  | (k0, v0) :: rest, k, hnot => by
      simp only [List.map_cons, List.mem_cons, not_or] at hnot
      have hne : k0 ≠ k := fun heq => hnot.1 heq.symm
      simp [lookupAssoc, hne]
      exact lookupAssoc_none_of_not_mem_keys hnot.2

/-- A single top-level declaration in a Zed module, carrying a concrete value for
    end-to-end linked evaluation checks. -/
structure TopDecl where
  name : String
  vis  : Visibility
  val  : Nat
  deriving DecidableEq, Repr

/-- A selective import declaration `import targetMod.{names}`. -/
structure SelImport where
  targetMod : String
  names     : List String
  deriving DecidableEq, Repr

/-- A whole-module alias `import targetMod as aliasName`. -/
structure ModAlias where
  aliasName : String
  targetMod : String
  deriving DecidableEq, Repr

/-- A single module in a multi-module Zed workspace. -/
structure ModuleUnit where
  idx        : Nat
  name       : String
  isEntry    : Bool
  decls      : List TopDecl
  selImports : List SelImport
  aliases    : List ModAlias
  deriving DecidableEq, Repr

/-- Mirrors `own` in `collect_module_decl_maps`: maps every top-level declaration
    (both `local` and `pub`) in module `m` to its linked symbol name. -/
def collectOwn (m : ModuleUnit) : List (String × String) :=
  m.decls.map (fun d => (d.name, mangleDeclName m.idx m.isEntry d.vis d.name))

/-- Mirrors `pub_ex` in `record_top_decl` / `collect_module_decl_maps`:
    records ONLY `vis = .pub` declarations; `local` declarations are excluded. -/
def collectPubEx (m : ModuleUnit) : List (String × String) :=
  (m.decls.filter (fun d => d.vis == .pub)).map
    (fun d => (d.name, mangleDeclName m.idx m.isEntry d.vis d.name))

/-- Workspace export table mapping each module name to its `pub_ex` map. -/
abbrev WsExports := List (String × List (String × String))

def buildWsExports (ws : List ModuleUnit) : WsExports :=
  ws.map (fun m => (m.name, collectPubEx m))

/-- Structured resolve errors mirroring `WorkspaceLinkErr` in `workspace_link.zed`. -/
inductive LinkResolveErr where
  | unresolvedImport (targetMod : String) (sym : String)
  | ambiguousImport (targetMod : String) (sym : String)
  | unknownAlias (aliasName : String)
  | unresolvedQualified (targetMod : String) (sym : String)
  deriving DecidableEq, Repr

/-- Mirrors one iteration of `resolve_selective_names` in `workspace_link.zed`. -/
def resolveSelectiveOne (wsEx : WsExports) (sel : List (String × String))
    (targetMod : String) (sym : String) :
    Except LinkResolveErr (List (String × String)) :=
  let modEx := (lookupAssoc wsEx targetMod).getD []
  match lookupAssoc modEx sym with
  | none => .error (.unresolvedImport targetMod sym)
  | some linked =>
      match lookupAssoc sel sym with
      | some prev =>
          if prev = linked then .ok sel
          else .error (.ambiguousImport targetMod sym)
      | none => .ok ((sym, linked) :: sel)

/-- Resolves a list of selectively imported symbol names from `targetMod`. -/
def resolveSelectiveList (wsEx : WsExports) (targetMod : String) :
    List String → List (String × String) → Except LinkResolveErr (List (String × String))
  | [], sel => .ok sel
  | s :: rest, sel => do
      let sel' ← resolveSelectiveOne wsEx sel targetMod s
      resolveSelectiveList wsEx targetMod rest sel'

/-- Resolves all selective import clauses of a module in order. -/
def resolveAllSelectiveImports (wsEx : WsExports) :
    List SelImport → List (String × String) → Except LinkResolveErr (List (String × String))
  | [], sel => .ok sel
  | imp :: rest, sel => do
      let sel' ← resolveSelectiveList wsEx imp.targetMod imp.names sel
      resolveAllSelectiveImports wsEx rest sel'

/-- Resolves an unqualified identifier `sym` inside module `m` with validated selective
    imports `sel`: own declarations (`local` or `pub`) take precedence over selective imports. -/
def resolveUnqualified (m : ModuleUnit) (sel : List (String × String)) (sym : String) :
    Option String :=
  match lookupAssoc (collectOwn m) sym with
  | some linked => some linked
  | none => lookupAssoc sel sym

/-- Resolves a qualified alias reference `aliasName.sym` inside module `m`. -/
def resolveQualified (wsEx : WsExports) (m : ModuleUnit) (aliasName sym : String) :
    Except LinkResolveErr String :=
  match lookupAssoc (m.aliases.map (fun a => (a.aliasName, a.targetMod))) aliasName with
  | none => .error (.unknownAlias aliasName)
  | some targetMod =>
      let modEx := (lookupAssoc wsEx targetMod).getD []
      match lookupAssoc modEx sym with
      | none => .error (.unresolvedQualified targetMod sym)
      | some linked => .ok linked

/-- Flat linked program table produced by concatenating all mangled module declarations. -/
def linkModule (m : ModuleUnit) : List (String × Nat) :=
  m.decls.map (fun d => (mangleDeclName m.idx m.isEntry d.vis d.name, d.val))

def linkWorkspace (ws : List ModuleUnit) : List (String × Nat) :=
  ws.flatMap linkModule

/-- Evaluates an unqualified symbol reference inside module `m` against the flat linked table. -/
def evalUnqualifiedLinked (linkedTable : List (String × Nat)) (m : ModuleUnit)
    (sel : List (String × String)) (sym : String) : Option Nat :=
  match resolveUnqualified m sel sym with
  | none => none
  | some linkedName => lookupAssoc linkedTable linkedName

/-- Well-formedness invariants of a multi-module workspace:
    1. Distinct module indices (`idx`).
    2. Distinct module names (`name`).
    3. At most one entry module (`isEntry = true`).
    4. Every module has duplicate-free declaration names (`decls.map name` is `Nodup`).
    5. All user declaration names are reserved-prefix free (`isSurfaceIdent`). -/
structure WorkspaceWF (ws : List ModuleUnit) : Prop where
  idxNodup   : (ws.map ModuleUnit.idx).Nodup
  nameNodup  : (ws.map ModuleUnit.name).Nodup
  entryUniq  : ∀ m1 ∈ ws, ∀ m2 ∈ ws, m1.isEntry = true → m2.isEntry = true → m1.idx = m2.idx
  declsNodup : ∀ m ∈ ws, (m.decls.map TopDecl.name).Nodup
  surfIdents : ∀ m ∈ ws, ∀ d ∈ m.decls, isSurfaceIdent d.name

/-! ============================================================================
    Part 3: Public Export Isolation & Selective Import Filtering Theorems
    ============================================================================ -/

/-- **Theorem 6 (`pubEx_never_contains_local`)**:
    In any module with unique declaration names, a `local` declaration NEVER appears
    in `collectPubEx m` (`pub_ex`). -/
theorem pubEx_never_contains_local {m : ModuleUnit} {d : TopDecl}
    (hnd : (m.decls.map TopDecl.name).Nodup)
    (hmem : d ∈ m.decls)
    (hloc : d.vis = .local) :
    lookupAssoc (collectPubEx m) d.name = none := by
  apply lookupAssoc_none_of_not_mem_keys
  intro hkey
  unfold collectPubEx at hkey
  simp only [List.map_map, List.mem_map, List.mem_filter, Function.comp_apply,
    beq_iff_eq] at hkey
  rcases hkey with ⟨d', ⟨hd'mem, hd'pub⟩, hd'name⟩
  have heq : d' = d := mem_eq_of_nodup_map hnd hd'mem hmem hd'name
  subst heq
  rw [hloc] at hd'pub
  cases hd'pub

/-- **Theorem 7 (`pubEx_sound_provenance`)**:
    Every `(nm, linked)` entry returned by `lookupAssoc (collectPubEx m) nm` comes from an
    actual `vis = .pub` declaration in `m` with `linked = mangleDeclName m.idx m.isEntry .pub nm`. -/
theorem pubEx_sound_provenance {m : ModuleUnit} {nm linked : String}
    (h : lookupAssoc (collectPubEx m) nm = some linked) :
    ∃ d ∈ m.decls, d.name = nm ∧ d.vis = .pub ∧
      linked = mangleDeclName m.idx m.isEntry .pub nm := by
  have hmem := lookupAssoc_mem h
  unfold collectPubEx at hmem
  simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hmem
  rcases hmem with ⟨d, ⟨hdmem, hdpub⟩, hpair⟩
  injection hpair with hnm hlnk
  refine ⟨d, hdmem, hnm, hdpub, ?_⟩
  rw [← hlnk, hnm, hdpub]

/-- Helper: looking up module `m.name` in `buildWsExports ws` recovers `collectPubEx m`. -/
theorem lookup_buildWsExports {ws : List ModuleUnit} {m : ModuleUnit}
    (hnameNodup : (ws.map ModuleUnit.name).Nodup)
    (hm : m ∈ ws) :
    lookupAssoc (buildWsExports ws) m.name = some (collectPubEx m) := by
  apply lookupAssoc_eq_some_of_nodup
  · simpa [buildWsExports, List.map_map, Function.comp_def] using hnameNodup
  · exact List.mem_map.mpr ⟨m, hm, rfl⟩

/-- **Theorem 8 (`resolveSelective_blocks_private_local`)**:
    Attempting to selectively import a `local` declaration `d` from module `mB`
    ALWAYS fails closed with `.error (.unresolvedImport mB.name d.name)`. -/
theorem resolveSelective_blocks_private_local {ws : List ModuleUnit} {mB : ModuleUnit}
    {d : TopDecl} {sel : List (String × String)}
    (hwf : WorkspaceWF ws)
    (hmB : mB ∈ ws)
    (hd : d ∈ mB.decls)
    (hloc : d.vis = .local) :
    resolveSelectiveOne (buildWsExports ws) sel mB.name d.name =
      .error (.unresolvedImport mB.name d.name) := by
  unfold resolveSelectiveOne
  rw [lookup_buildWsExports hwf.nameNodup hmB]
  simp only [Option.getD_some]
  rw [pubEx_never_contains_local (hwf.declsNodup mB hmB) hd hloc]

/-- **Theorem 9 (`resolveQualified_blocks_private_local`)**:
    Qualified alias access `aliasName.sym` targeting a `local` declaration `d` in `mB`
    ALWAYS fails closed with `.error (.unresolvedQualified mB.name d.name)`. -/
theorem resolveQualified_blocks_private_local {ws : List ModuleUnit} {mA mB : ModuleUnit}
    {aliasName : String} {d : TopDecl}
    (hwf : WorkspaceWF ws)
    (hmB : mB ∈ ws)
    (hd : d ∈ mB.decls)
    (hloc : d.vis = .local)
    (halias : lookupAssoc (mA.aliases.map (fun a => (a.aliasName, a.targetMod))) aliasName =
      some mB.name) :
    resolveQualified (buildWsExports ws) mA aliasName d.name =
      .error (.unresolvedQualified mB.name d.name) := by
  unfold resolveQualified
  rw [halias]
  dsimp only
  rw [lookup_buildWsExports hwf.nameNodup hmB]
  simp only [Option.getD_some]
  rw [pubEx_never_contains_local (hwf.declsNodup mB hmB) hd hloc]

/-- Helper: `resolveSelectiveOne` only ever inserts `(sym, linked)` where `sym` is the
    requested symbol and `linked` came from `wsEx targetMod`. -/
theorem resolveSelectiveOne_mem_inv {wsEx : WsExports} {sel sel' : List (String × String)}
    {targetMod sym k linked : String}
    (hok : resolveSelectiveOne wsEx sel targetMod sym = .ok sel')
    (hmem : (k, linked) ∈ sel') :
    (k, linked) ∈ sel ∨
      (k = sym ∧ lookupAssoc ((lookupAssoc wsEx targetMod).getD []) sym = some linked) := by
  unfold resolveSelectiveOne at hok
  dsimp only at hok
  cases hlook : lookupAssoc ((lookupAssoc wsEx targetMod).getD []) sym with
  | none =>
      rw [hlook] at hok
      cases hok
  | some lnk =>
      rw [hlook] at hok
      cases hprev : lookupAssoc sel sym with
      | some prev =>
          rw [hprev] at hok
          dsimp only at hok
          split at hok
          · injection hok with hsel
            subst hsel
            exact Or.inl hmem
          · cases hok
      | none =>
          rw [hprev] at hok
          injection hok with hsel
          subst hsel
          rcases List.mem_cons.mp hmem with heq | htail
          · injection heq with hk hlnk
            subst hk; subst hlnk
            exact Or.inr ⟨rfl, rfl⟩
          · exact Or.inl htail

theorem resolveSelectiveList_mem_inv {wsEx : WsExports} {targetMod : String} :
    ∀ {names : List String} {sel sel' : List (String × String)} {k linked : String},
      resolveSelectiveList wsEx targetMod names sel = .ok sel' →
      (k, linked) ∈ sel' →
      (k, linked) ∈ sel ∨
        (k ∈ names ∧ lookupAssoc ((lookupAssoc wsEx targetMod).getD []) k = some linked)
  | [], _, _, _, _, hok, hmem => by
      injection hok with hsel
      subst hsel
      exact Or.inl hmem
  | s :: rest, sel, sel', k, linked, hok, hmem => by
      unfold resolveSelectiveList at hok
      cases h1 : resolveSelectiveOne wsEx sel targetMod s with
      | error e =>
          rw [h1] at hok
          cases hok
      | ok sel1 =>
          rw [h1] at hok
          simp only [bind, Except.bind] at hok
          rcases resolveSelectiveList_mem_inv hok hmem with hsel1 | ⟨hrest, hlook⟩
          · rcases resolveSelectiveOne_mem_inv h1 hsel1 with hsel0 | ⟨rfl, hlook1⟩
            · exact Or.inl hsel0
            · exact Or.inr ⟨List.mem_cons_self .., hlook1⟩
          · exact Or.inr ⟨List.mem_cons_of_mem s hrest, hlook⟩

theorem resolveAllSelectiveImports_mem_inv {wsEx : WsExports} :
    ∀ {imps : List SelImport} {sel sel' : List (String × String)} {k linked : String},
      resolveAllSelectiveImports wsEx imps sel = .ok sel' →
      (k, linked) ∈ sel' →
      (k, linked) ∈ sel ∨
        ∃ imp ∈ imps, k ∈ imp.names ∧
          lookupAssoc ((lookupAssoc wsEx imp.targetMod).getD []) k = some linked
  | [], _, _, _, _, hok, hmem => by
      injection hok with hsel
      subst hsel
      exact Or.inl hmem
  | imp :: rest, sel, sel', k, linked, hok, hmem => by
      unfold resolveAllSelectiveImports at hok
      cases h1 : resolveSelectiveList wsEx imp.targetMod imp.names sel with
      | error e =>
          rw [h1] at hok
          cases hok
      | ok sel1 =>
          rw [h1] at hok
          simp only [bind, Except.bind] at hok
          rcases resolveAllSelectiveImports_mem_inv hok hmem with hsel1 | ⟨imp2, himp2, hkn, hlook⟩
          · rcases resolveSelectiveList_mem_inv h1 hsel1 with hsel0 | ⟨hkn1, hlook1⟩
            · exact Or.inl hsel0
            · exact Or.inr ⟨imp, List.mem_cons_self .., hkn1, hlook1⟩
          · exact Or.inr ⟨imp2, List.mem_cons_of_mem imp himp2, hkn, hlook⟩

/-- **Theorem 10 (`resolveSelective_blocks_unimported_pub`)**:
    Selective import filtering blocks EVERY unimported symbol: if `sym` does not appear
    in any `SelImport` of `imps`, then `lookupAssoc sel sym = none` even if dependency
    modules export `sym` as `pub`. -/
theorem resolveSelective_blocks_unimported_pub {wsEx : WsExports} {imps : List SelImport}
    {sel : List (String × String)} {sym : String}
    (hok : resolveAllSelectiveImports wsEx imps [] = .ok sel)
    (hnotImp : ∀ imp ∈ imps, sym ∉ imp.names) :
    lookupAssoc sel sym = none := by
  cases h : lookupAssoc sel sym with
  | none => rfl
  | some linked =>
      have hmem := lookupAssoc_mem h
      rcases resolveAllSelectiveImports_mem_inv hok hmem with hnil | ⟨imp, himp, hsym, _⟩
      · cases hnil
      · exact absurd hsym (hnotImp imp himp)

/-- **Theorem 11 (`resolveSelective_sound_provenance`)**:
    Every binding `(sym, linked)` in a validated selective import table `sel` corresponds
    to an explicitly imported `pub` declaration in some workspace module `mT` — NEVER a
    `local` declaration. -/
theorem resolveSelective_sound_provenance {ws : List ModuleUnit} {imps : List SelImport}
    {sel : List (String × String)} {sym linked : String}
    (hok : resolveAllSelectiveImports (buildWsExports ws) imps [] = .ok sel)
    (hlook : lookupAssoc sel sym = some linked) :
    ∃ imp ∈ imps, sym ∈ imp.names ∧
      ∃ mT ∈ ws, mT.name = imp.targetMod ∧
        ∃ d ∈ mT.decls, d.name = sym ∧ d.vis = .pub ∧
          linked = mangleDeclName mT.idx mT.isEntry .pub sym := by
  have hmem := lookupAssoc_mem hlook
  rcases resolveAllSelectiveImports_mem_inv hok hmem with hnil | ⟨imp, himp, hsym, hmodEx⟩
  · cases hnil
  · cases hws : lookupAssoc (buildWsExports ws) imp.targetMod with
    | none =>
        rw [hws] at hmodEx
        simp [lookupAssoc] at hmodEx
    | some pubEx =>
        rw [hws] at hmodEx
        simp only [Option.getD_some] at hmodEx
        have hwsMem := lookupAssoc_mem hws
        unfold buildWsExports at hwsMem
        simp only [List.mem_map] at hwsMem
        rcases hwsMem with ⟨mT, hmT, hpair⟩
        injection hpair with hname hpubEq
        subst hpubEq
        obtain ⟨d, hd, hdname, hdvis, hlnk⟩ := pubEx_sound_provenance hmodEx
        exact ⟨imp, himp, hsym, mT, hmT, hname, d, hd, hdname, hdvis, hlnk⟩

/-- **Theorem 12 (`cross_module_local_zero_leakage`)**:
    Zero Cross-Module `local` Leakage: in any well-formed workspace, for any two distinct
    modules `mA, mB ∈ ws` (`mA.idx ≠ mB.idx`) and any `local` declaration `d` in `mB`,
    unqualified resolution in `mA` (using `mA`'s own scope and validated selective imports)
    can NEVER resolve to `mB`'s linked `local` symbol `manglePrefixed mB.idx d.name`. -/
theorem cross_module_local_zero_leakage {ws : List ModuleUnit} {mA mB : ModuleUnit}
    {d : TopDecl} {sel : List (String × String)} {sym : String}
    (hwf : WorkspaceWF ws)
    (hmA : mA ∈ ws)
    (hmB : mB ∈ ws)
    (hne : mA.idx ≠ mB.idx)
    (hd : d ∈ mB.decls)
    (hloc : d.vis = .local)
    (hselOk : resolveAllSelectiveImports (buildWsExports ws) mA.selImports [] = .ok sel) :
    resolveUnqualified mA sel sym ≠ some (manglePrefixed mB.idx d.name) := by
  intro hres
  unfold resolveUnqualified at hres
  cases hown : lookupAssoc (collectOwn mA) sym with
  | some linked =>
      rw [hown] at hres
      injection hres with hlnkEq
      have hmem := lookupAssoc_mem hown
      unfold collectOwn at hmem
      simp only [List.mem_map] at hmem
      rcases hmem with ⟨dA, hdA, hpair⟩
      injection hpair with _ hlnkA
      rw [← hlnkA] at hlnkEq
      have hBlnk : manglePrefixed mB.idx d.name = mangleDeclName mB.idx mB.isEntry d.vis d.name := by
        simp [mangleDeclName, hloc]
      rw [hBlnk] at hlnkEq
      have ⟨hidxEq, _⟩ := mangleDeclName_global_injective
        (hwf.entryUniq mA hmA mB hmB)
        (hwf.surfIdents mA hmA dA hdA)
        (hwf.surfIdents mB hmB d hd)
        hlnkEq
      exact hne hidxEq
  | none =>
      rw [hown] at hres
      obtain ⟨_, _, _, mT, hmT, _, dT, hdT, hdTname, hdTpub, hlnkT⟩ :=
        resolveSelective_sound_provenance hselOk hres
      have hBlnk : manglePrefixed mB.idx d.name = mangleDeclName mB.idx mB.isEntry d.vis d.name := by
        simp [mangleDeclName, hloc]
      rw [hBlnk, ← hdTname] at hlnkT
      have ⟨hidxEq, hnameEq⟩ := mangleDeclName_global_injective
        (hwf.entryUniq mB hmB mT hmT)
        (hwf.surfIdents mB hmB d hd)
        (hwf.surfIdents mT hmT dT hdT)
        hlnkT
      have hmEq : mB = mT := mem_eq_of_nodup_map hwf.idxNodup hmB hmT hidxEq
      subst hmEq
      have hdEq : d = dT := mem_eq_of_nodup_map (hwf.declsNodup mB hmB) hd hdT hnameEq
      subst hdEq
      rw [hloc] at hdTpub
      cases hdTpub

/-! ============================================================================
    Part 4: Flat Linked Symbol Table Collision-Freedom & Evaluation Preservation
    ============================================================================ -/

/-- Helper: `linkModule` keys are duplicate-free for any list of declarations with
    unique reserved-prefix-free names. -/
theorem linkDecls_nodup_keys {modIdx : Nat} {isEntry : Bool} :
    ∀ {ds : List TopDecl},
      (ds.map TopDecl.name).Nodup →
      (∀ d ∈ ds, isSurfaceIdent d.name) →
      (ds.map (fun d => mangleDeclName modIdx isEntry d.vis d.name)).Nodup
  | [], _, _ => List.nodup_nil
  | d :: ds, hnd, hsurf => by
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      constructor
      · intro hmem
        simp only [List.mem_map] at hmem
        rcases hmem with ⟨d', hd', heq⟩
        have ⟨_, hnameEq⟩ := mangleDeclName_global_injective
          (fun _ _ => rfl)
          (hsurf d' (List.mem_cons_of_mem d hd'))
          (hsurf d (List.mem_cons_self ..))
          heq
        exact hnd.1 (List.mem_map.mpr ⟨d', hd', hnameEq⟩)
      · exact linkDecls_nodup_keys hnd.2 (fun x hx => hsurf x (List.mem_cons_of_mem d hx))

theorem linkModule_nodup_keys {m : ModuleUnit}
    (hnd : (m.decls.map TopDecl.name).Nodup)
    (hsurf : ∀ d ∈ m.decls, isSurfaceIdent d.name) :
    ((linkModule m).map Prod.fst).Nodup := by
  unfold linkModule
  simpa [List.map_map, Function.comp_def] using
    (linkDecls_nodup_keys (modIdx := m.idx) (isEntry := m.isEntry) hnd hsurf)

/-- Helper: `List.Nodup` is preserved by `flatMap` when each block is `Nodup` and
    blocks from distinct elements are pairwise disjoint. -/
theorem nodup_flatMap_of_disjoint {α β : Type} {f : α → List β} :
    ∀ {xs : List α},
      xs.Nodup →
      (∀ x ∈ xs, (f x).Nodup) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b ∈ f x, b ∉ f y) →
      (xs.flatMap f).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: xs, hnd, hblock, hdisj => by
      simp only [List.nodup_cons] at hnd
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hblock x (List.mem_cons_self ..), ?_, ?_⟩
      · exact nodup_flatMap_of_disjoint hnd.2
          (fun y hy => hblock y (List.mem_cons_of_mem x hy))
          (fun y hy z hz hyz => hdisj y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz) hyz)
      · intro a ha b hb hab
        subst hab
        simp only [List.mem_flatMap] at hb
        rcases hb with ⟨y, hy, hay⟩
        have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ hy)
        exact hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem x hy) hxy a ha hay

/-- **Theorem 13 (`linkWorkspace_nodup_keys`)**:
    Zero Cross-Module Collisions: in any well-formed workspace, the flat linked symbol
    table `(linkWorkspace ws).map Prod.fst` is strictly duplicate-free (`List.Nodup`). -/
theorem linkWorkspace_nodup_keys {ws : List ModuleUnit} (hwf : WorkspaceWF ws) :
    ((linkWorkspace ws).map Prod.fst).Nodup := by
  unfold linkWorkspace
  rw [List.map_flatMap]
  have hwsNodup : ws.Nodup := nodup_of_map_nodup hwf.idxNodup
  apply nodup_flatMap_of_disjoint hwsNodup
  · intro m hm
    exact linkModule_nodup_keys (hwf.declsNodup m hm) (hwf.surfIdents m hm)
  · intro m1 hm1 m2 hm2 hne b hb1 hb2
    simp only [linkModule, List.map_map, List.mem_map, Function.comp_apply] at hb1 hb2
    rcases hb1 with ⟨d1, hd1, rfl⟩
    rcases hb2 with ⟨d2, hd2, heq⟩
    have ⟨hidxEq, _⟩ := mangleDeclName_global_injective
      (hwf.entryUniq m2 hm2 m1 hm1)
      (hwf.surfIdents m2 hm2 d2 hd2)
      (hwf.surfIdents m1 hm1 d1 hd1)
      heq
    exact hne (mem_eq_of_nodup_map hwf.idxNodup hm1 hm2 hidxEq.symm)

/-- **Theorem 14 (`linked_eval_own_decl_exact`)**:
    Evaluating an unqualified reference to a module's own declaration `d` (`local` or `pub`)
    in the flat linked table yields **exact** `some d.val`, completely immune to identically
    named `local` or `pub` declarations in any sibling module. -/
theorem linked_eval_own_decl_exact {ws : List ModuleUnit} {m : ModuleUnit}
    {d : TopDecl} {sel : List (String × String)}
    (hwf : WorkspaceWF ws)
    (hm : m ∈ ws)
    (hd : d ∈ m.decls) :
    evalUnqualifiedLinked (linkWorkspace ws) m sel d.name = some d.val := by
  unfold evalUnqualifiedLinked resolveUnqualified
  have hown : lookupAssoc (collectOwn m) d.name =
      some (mangleDeclName m.idx m.isEntry d.vis d.name) := by
    apply lookupAssoc_eq_some_of_nodup
    · simpa [collectOwn, List.map_map, Function.comp_def] using hwf.declsNodup m hm
    · exact List.mem_map.mpr ⟨d, hd, rfl⟩
  rw [hown]
  apply lookupAssoc_eq_some_of_nodup (linkWorkspace_nodup_keys hwf)
  unfold linkWorkspace
  exact List.mem_flatMap.mpr ⟨m, hm, List.mem_map.mpr ⟨d, hd, rfl⟩⟩

/-- **Theorem 15 (`linked_eval_selective_pub_exact`)**:
    Evaluating an unqualified reference to a selectively imported `pub` declaration `d`
    from dependency `mB` (not shadowed by `mA`'s own declarations) in the flat linked
    table yields **exact** `some d.val`. -/
theorem linked_eval_selective_pub_exact {ws : List ModuleUnit} {mA mB : ModuleUnit}
    {d : TopDecl} {sel : List (String × String)}
    (hwf : WorkspaceWF ws)
    (hmB : mB ∈ ws)
    (hd : d ∈ mB.decls)
    (hpub : d.vis = .pub)
    (hnoShadow : lookupAssoc (collectOwn mA) d.name = none)
    (hsel : lookupAssoc sel d.name = some (mangleDeclName mB.idx mB.isEntry .pub d.name)) :
    evalUnqualifiedLinked (linkWorkspace ws) mA sel d.name = some d.val := by
  unfold evalUnqualifiedLinked resolveUnqualified
  rw [hnoShadow, hsel]
  apply lookupAssoc_eq_some_of_nodup (linkWorkspace_nodup_keys hwf)
  unfold linkWorkspace
  refine List.mem_flatMap.mpr ⟨mB, hmB, ?_⟩
  have hmem : (mangleDeclName mB.idx mB.isEntry d.vis d.name, d.val) ∈ linkModule mB :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  simpa [hpub] using hmem

/-! ============================================================================
    Part 5: Master Composition Theorem
    ============================================================================ -/

/-- **Theorem 16 (`codex_f1_module_scope_local_mangling_sound`)**:
    Master composition theorem uniting:
      (1) Unconditional injectivity of module-qualified `local` mangling `zm<idx>__<name>`,
      (2) Flat linked symbol table collision-freedom (`List.Nodup`),
      (3) Zero cross-module `local` leakage into any sibling module's scope,
      (4) Unimported `pub` symbols blocked by selective import filtering,
      (5) Exact evaluation preservation for own `local`/`pub` declarations in the flat linked table. -/
theorem codex_f1_module_scope_local_mangling_sound
    {ws : List ModuleUnit} (hwf : WorkspaceWF ws) :
    (∀ m1 m2 n1 n2, manglePrefixed m1 n1 = manglePrefixed m2 n2 → m1 = m2 ∧ n1 = n2) ∧
    ((linkWorkspace ws).map Prod.fst).Nodup ∧
    (∀ mA ∈ ws, ∀ mB ∈ ws, mA.idx ≠ mB.idx →
      ∀ d ∈ mB.decls, d.vis = .local →
      ∀ sel, resolveAllSelectiveImports (buildWsExports ws) mA.selImports [] = .ok sel →
      ∀ sym, resolveUnqualified mA sel sym ≠ some (manglePrefixed mB.idx d.name)) ∧
    (∀ imps sel sym,
      resolveAllSelectiveImports (buildWsExports ws) imps [] = .ok sel →
      (∀ imp ∈ imps, sym ∉ imp.names) →
      lookupAssoc sel sym = none) ∧
    (∀ m ∈ ws, ∀ d ∈ m.decls, ∀ sel,
      evalUnqualifiedLinked (linkWorkspace ws) m sel d.name = some d.val) :=
  ⟨fun _ _ _ _ h => manglePrefixed_injective h,
   linkWorkspace_nodup_keys hwf,
   fun _ hmA _ hmB hne _ hd hloc _ hok _ =>
     cross_module_local_zero_leakage hwf hmA hmB hne hd hloc hok,
   fun _ _ _ hok hnotImp =>
     resolveSelective_blocks_unimported_pub hok hnotImp,
   fun _ hm _ hd _ =>
     linked_eval_own_decl_exact hwf hm hd⟩

/-! ============================================================================
    Part 6: Six Constructive Negative-Control Theorems (Fail-Closed & Bug Witnesses)
    ============================================================================ -/

/-- Concrete decimal evaluation lemmas for small module indices used in executable witnesses. -/
theorem natToDec_0 : natToDec 0 = ['0'] := by
  unfold natToDec
  rw [natToDecRev.eq_def]
  decide

theorem natToDec_1 : natToDec 1 = ['1'] := by
  unfold natToDec
  rw [natToDecRev.eq_def]
  decide

theorem natToDec_2 : natToDec 2 = ['2'] := by
  unfold natToDec
  rw [natToDecRev.eq_def]
  decide

theorem natToDec_12 : natToDec 12 = ['1', '2'] := by
  unfold natToDec
  rw [natToDecRev.eq_def]
  simp only [show ¬(12 < 10) by decide, ↓reduceDIte]
  rw [show 12 % 10 = 2 by decide, show 12 / 10 = 1 by decide]
  rw [natToDecRev.eq_def]
  decide

/-- Buggy unmangled flat linker that drops module prefixes (witness for Negative Control 1). -/
def buggyUnmangledLinkWorkspace (ws : List ModuleUnit) : List (String × Nat) :=
  ws.flatMap (fun m => m.decls.map (fun d => (d.name, d.val)))

/-- Buggy leaky import-all resolver that imports every `pub` symbol from `targetMod`
    instead of filtering by `imp.names` (witness for Negative Control 3). -/
def buggyImportAll (wsEx : WsExports) (targetMod : String) : List (String × String) :=
  (lookupAssoc wsEx targetMod).getD []

/-- Buggy delimiter-less prefix `"zm" ++ natToDec modIdx ++ nm` without `"__"`
    (witness for Negative Control 6). -/
def buggyDelimiterlessMangle (modIdx : Nat) (nm : String) : String :=
  String.ofList (['z', 'm'] ++ natToDec modIdx ++ nm.toList)

/-- **Negative Control 1 (`neg_ctrl_1_unmangled_flat_link_local_collision`)**:
    Without module-qualified `local` mangling, two modules defining `local helper = 10`
    and `local helper = 20` collide on `"helper"` in the flat linked table, causing module B
    to observe module A's `10` instead of `20`. Under `mangleDeclName`, they map to distinct
    keys `"zm0__helper"` and `"zm1__helper"` and both evaluate to their exact values. -/
theorem neg_ctrl_1_unmangled_flat_link_local_collision :
    let mA : ModuleUnit := {
      idx := 0, name := "mod_a", isEntry := false,
      decls := [{ name := "helper", vis := .local, val := 10 }],
      selImports := [], aliases := []
    }
    let mB : ModuleUnit := {
      idx := 1, name := "mod_b", isEntry := true,
      decls := [{ name := "helper", vis := .local, val := 20 }],
      selImports := [], aliases := []
    }
    let ws := [mA, mB]
    lookupAssoc (buggyUnmangledLinkWorkspace ws) "helper" = some 10 ∧
    lookupAssoc (buggyUnmangledLinkWorkspace ws) "helper" ≠ some 20 ∧
    evalUnqualifiedLinked (linkWorkspace ws) mA [] "helper" = some 10 ∧
    evalUnqualifiedLinked (linkWorkspace ws) mB [] "helper" = some 20 := by
  simp [buggyUnmangledLinkWorkspace, evalUnqualifiedLinked, resolveUnqualified,
    collectOwn, linkWorkspace, linkModule, mangleDeclName, manglePrefixed, modPrefixChars,
    natToDec_0, natToDec_1, lookupAssoc]

/-- **Negative Control 2 (`neg_ctrl_2_selective_import_local_fails_closed`)**:
    Selective import `import mod_b.{secret}` where `secret` is `local` in `mod_b`
    fails closed with `.error (.unresolvedImport "mod_b" "secret")`. -/
theorem neg_ctrl_2_selective_import_local_fails_closed :
    let mB : ModuleUnit := {
      idx := 1, name := "mod_b", isEntry := false,
      decls := [
        { name := "secret", vis := .local, val := 99 },
        { name := "public_api", vis := .pub, val := 42 }
      ],
      selImports := [], aliases := []
    }
    let wsEx := buildWsExports [mB]
    resolveAllSelectiveImports wsEx [{ targetMod := "mod_b", names := ["secret"] }] [] =
      .error (.unresolvedImport "mod_b" "secret") := by
  simp [buildWsExports, collectPubEx, resolveAllSelectiveImports, resolveSelectiveList,
    resolveSelectiveOne, lookupAssoc, mangleDeclName, manglePrefixed, modPrefixChars, natToDec_1,
    bind, Except.bind]

/-- **Negative Control 3 (`neg_ctrl_3_unimported_pub_blocked_vs_leaky_import_all`)**:
    When `mod_b` exports both `pub f` and `pub g`, and `mod_a` selectively imports only
    `import mod_b.{f}`, `"f"` resolves cleanly to `mod_b`'s `f` while `"g"` is blocked
    (`none`) — whereas a leaky import-all resolver exposes `"g"`. -/
theorem neg_ctrl_3_unimported_pub_blocked_vs_leaky_import_all :
    let mB : ModuleUnit := {
      idx := 1, name := "mod_b", isEntry := false,
      decls := [
        { name := "f", vis := .pub, val := 11 },
        { name := "g", vis := .pub, val := 22 }
      ],
      selImports := [], aliases := []
    }
    let mA : ModuleUnit := {
      idx := 0, name := "mod_a", isEntry := true,
      decls := [{ name := "main", vis := .pub, val := 0 }],
      selImports := [{ targetMod := "mod_b", names := ["f"] }],
      aliases := []
    }
    let ws := [mA, mB]
    let wsEx := buildWsExports ws
    (match resolveAllSelectiveImports wsEx mA.selImports [] with
     | .ok sel =>
         evalUnqualifiedLinked (linkWorkspace ws) mA sel "f" = some 11 ∧
         resolveUnqualified mA sel "g" = none
     | .error _ => False) ∧
    (lookupAssoc (buggyImportAll wsEx "mod_b") "g").isSome = true := by
  simp [buildWsExports, collectPubEx, resolveAllSelectiveImports, resolveSelectiveList,
    resolveSelectiveOne, evalUnqualifiedLinked, resolveUnqualified, collectOwn, linkWorkspace,
    linkModule, buggyImportAll, mangleDeclName, manglePrefixed, modPrefixChars,
    natToDec_0, natToDec_1, lookupAssoc, bind, Except.bind]

/-- **Negative Control 4 (`neg_ctrl_4_ambiguous_selective_import_fails_closed`)**:
    Selectively importing `pub shared` from two distinct modules `mod_b` and `mod_c`
    fails closed with `.error (.ambiguousImport "mod_c" "shared")`. -/
theorem neg_ctrl_4_ambiguous_selective_import_fails_closed :
    let mB : ModuleUnit := {
      idx := 1, name := "mod_b", isEntry := false,
      decls := [{ name := "shared", vis := .pub, val := 1 }],
      selImports := [], aliases := []
    }
    let mC : ModuleUnit := {
      idx := 2, name := "mod_c", isEntry := false,
      decls := [{ name := "shared", vis := .pub, val := 2 }],
      selImports := [], aliases := []
    }
    let wsEx := buildWsExports [mB, mC]
    resolveAllSelectiveImports wsEx [
      { targetMod := "mod_b", names := ["shared"] },
      { targetMod := "mod_c", names := ["shared"] }
    ] [] = .error (.ambiguousImport "mod_c" "shared") := by
  simp [buildWsExports, collectPubEx, resolveAllSelectiveImports, resolveSelectiveList,
    resolveSelectiveOne, lookupAssoc, mangleDeclName, manglePrefixed, modPrefixChars,
    natToDec_1, natToDec_2, bind, Except.bind]

/-- **Negative Control 5 (`neg_ctrl_5_qualified_alias_local_fails_closed`)**:
    Qualified alias access `b.secret` targeting a `local` declaration in `mod_b`
    fails closed with `.error (.unresolvedQualified "mod_b" "secret")`, while
    `b.public_api` succeeds. -/
theorem neg_ctrl_5_qualified_alias_local_fails_closed :
    let mB : ModuleUnit := {
      idx := 1, name := "mod_b", isEntry := false,
      decls := [
        { name := "secret", vis := .local, val := 99 },
        { name := "public_api", vis := .pub, val := 42 }
      ],
      selImports := [], aliases := []
    }
    let mA : ModuleUnit := {
      idx := 0, name := "mod_a", isEntry := true,
      decls := [], selImports := [],
      aliases := [{ aliasName := "b", targetMod := "mod_b" }]
    }
    let wsEx := buildWsExports [mA, mB]
    resolveQualified wsEx mA "b" "secret" = .error (.unresolvedQualified "mod_b" "secret") ∧
    resolveQualified wsEx mA "b" "public_api" = .ok "zm1__public_api" := by
  simp [buildWsExports, collectPubEx, resolveQualified, lookupAssoc, mangleDeclName,
    manglePrefixed, modPrefixChars, natToDec_1]

/-- **Negative Control 6 (`neg_ctrl_6_delimiterless_prefix_collides_across_modules`)**:
    Without the `"__"` delimiter, module `1` with local `"2foo"` and module `12` with
    local `"foo"` both mangle to `"zm12foo"` (collision!), whereas `manglePrefixed`
    produces distinct `"zm1__2foo"` and `"zm12__foo"`. -/
theorem neg_ctrl_6_delimiterless_prefix_collides_across_modules :
    buggyDelimiterlessMangle 1 "2foo" = buggyDelimiterlessMangle 12 "foo" ∧
    manglePrefixed 1 "2foo" ≠ manglePrefixed 12 "foo" := by
  simp only [buggyDelimiterlessMangle, manglePrefixed, modPrefixChars, natToDec_1, natToDec_12]
  decide

/-! ============================================================================
    Part 7: Zero-Trust Kernel Axiom Verification (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.manglePrefixed_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms manglePrefixed_injective

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.mangleDeclName_global_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mangleDeclName_global_injective

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.pubEx_never_contains_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pubEx_never_contains_local

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.resolveSelective_blocks_private_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms resolveSelective_blocks_private_local

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.resolveSelective_blocks_unimported_pub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms resolveSelective_blocks_unimported_pub

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.cross_module_local_zero_leakage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cross_module_local_zero_leakage

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.linkWorkspace_nodup_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linkWorkspace_nodup_keys

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.codex_f1_module_scope_local_mangling_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms codex_f1_module_scope_local_mangling_sound

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.neg_ctrl_1_unmangled_flat_link_local_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_1_unmangled_flat_link_local_collision

/-- info: 'ZedVerify.CodexF1ModuleScopeLocalManglingSound.neg_ctrl_6_delimiterless_prefix_collides_across_modules' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_6_delimiterless_prefix_collides_across_modules

end ZedVerify.CodexF1ModuleScopeLocalManglingSound
