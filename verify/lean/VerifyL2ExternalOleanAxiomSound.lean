/-!
# Soundness of Out-of-Band `.olean` Verification (`L2`) and Baseline-Lock Hashing (`L3`)

Zero-trust, self-contained Lean 4.36 formalization of `CLAUDE_AUDIT` L2/L3 in
`scripts/check_lean_proofs.sh`, `scripts/lean_axiom_audit.lean`, and
`scripts/lean_audit_common.mjs`:

1. **Kernel Syntax, Proof Terms, and Standard Lean Logic:** Models formulas,
   natural-deduction kernel proof terms (including `debug.skipKernelTC` forged
   terms and `axiomInfo`/`opaqueInfo` constants), `leanchecker` replay, and
   semantic validity under truth valuations.
2. **Macro Hijacking vs. Out-of-Band Immunity (`L2`):** Proves that an in-band
   appended `#eval` check is vulnerable to `macro_rules` hijacking, whereas
   `leanchecker` replay + external `.olean` axiom inspection (`importModules`
   with `trustLevel := 0`, `loadExts := false` + `collectAxioms`) is strictly
   immune to any macro/elaborator redefinition inside the proof module, and
   that both `leanchecker` and external axiom inspection are necessary.
3. **Standard Kernel Provability Soundness (`L2`):** Proves every theorem in an
   `.olean` passing both `leanchecker` and external `collectAxioms ⊆ {propext,
   Classical.choice, Quot.sound}` with no `opaqueInfo`/`axiomInfo`/`sorryAx` is
   provable in standard Lean kernel logic, semantically valid, and never `False`.
4. **Baseline-Lock Signature Hashing (`L3`):** Proves canonical theorem-signature
   hashing + count locking detects any deleted theorem, weakened type signature,
   count tamper, or missing explicit theorem, composing with `L2` end-to-end.
-/

namespace VerifyL2ExternalOleanAxiomSound

abbrev DeclName := Nat
abbrev Digest := Nat

/-! ### 1. Core Formulas and Semantic Validity -/

inductive Formula where
  | fFalse | fTrue | atom (id : Nat) | imp (a b : Formula) | conj (a b : Formula)

def evalFormula (v : Nat → Bool) : Formula → Bool
  | .fFalse => false
  | .fTrue => true
  | .atom id => v id
  | .imp a b => (!evalFormula v a) || evalFormula v b
  | .conj a b => evalFormula v a && evalFormula v b

def ValidFormula (f : Formula) : Prop := ∀ v : Nat → Bool, evalFormula v f = true
def ContextHolds (v : Nat → Bool) (ctx : List Formula) : Prop :=
  ∀ f, f ∈ ctx → evalFormula v f = true

theorem valid_not_false : ¬ ValidFormula .fFalse := by
  intro h; have hf := h (fun _ => false); simp [evalFormula] at hf

theorem contextHolds_cons {v : Nat → Bool} {a : Formula} {ctx : List Formula}
    (ha : evalFormula v a = true) (hctx : ContextHolds v ctx) :
    ContextHolds v (a :: ctx) := by
  intro f hf; cases hf with | head => exact ha | tail _ hmem => exact hctx f hmem

/-! ### 2. Axioms, Kernel Proof Terms, and Constant Declarations -/

inductive AxiomKind where
  | axPropext | axClassicalChoice | axQuotSound | axSorry | axCustom (id : Nat)
  deriving DecidableEq

/-- Exact allowlist enforced by `scripts/lean_axiom_audit.lean`. -/
def isAllowedAxiom : AxiomKind → Bool
  | .axPropext | .axClassicalChoice | .axQuotSound => true
  | .axSorry | .axCustom _ => false

def IsStdAxiomSchema (ax : AxiomKind) (ty : Formula) : Prop :=
  isAllowedAxiom ax = true ∧ ValidFormula ty

inductive KernelProof where
  | hyp (idx : Nat)
  | introTrue
  | refDecl (name : DeclName)
  | refAxiom (ax : AxiomKind)
  | introImp (hypTy : Formula) (body : KernelProof)
  | modusPonens (fn arg : KernelProof)
  | introConj (left right : KernelProof)
  | elimConjL (pair : KernelProof)
  | elimConjR (pair : KernelProof)
  | exfalso (target : Formula) (proofFalse : KernelProof)
  | skipTcForge (claimed : Formula)

inductive ConstInfo where
  | ciThm (ty : Formula) (proof : KernelProof)
  | ciDefn (ty : Formula) (proof : KernelProof)
  | ciInduct (ty : Formula)
  | ciAxiom (ax : AxiomKind) (ty : Formula)
  | ciOpaque (ty : Formula)

structure EnvEntry where
  name : DeclName
  info : ConstInfo

def lookupEnv : List EnvEntry → DeclName → Option ConstInfo
  | [], _ => none
  | e :: rest, nm => if e.name = nm then some e.info else lookupEnv rest nm

def proofLocalAxioms : KernelProof → List AxiomKind
  | .hyp _ | .introTrue | .refDecl _ | .skipTcForge _ => []
  | .refAxiom ax => [ax]
  | .introImp _ b | .elimConjL b | .elimConjR b | .exfalso _ b => proofLocalAxioms b
  | .modusPonens a b | .introConj a b => proofLocalAxioms a ++ proofLocalAxioms b

def proofLocalRefs : KernelProof → List DeclName
  | .hyp _ | .introTrue | .refAxiom _ | .skipTcForge _ => []
  | .refDecl nm => [nm]
  | .introImp _ b | .elimConjL b | .elimConjR b | .exfalso _ b => proofLocalRefs b
  | .modusPonens a b | .introConj a b => proofLocalRefs a ++ proofLocalRefs b

/-- Transitive `Lean.collectAxioms` over an ordered `.olean` declaration DAG. -/
def collectEnvAxioms : List EnvEntry → DeclName → List AxiomKind
  | [], _ => []
  | e :: rest, nm =>
      if e.name = nm then
        match e.info with
        | .ciAxiom ax _ => [ax]
        | .ciOpaque _ => [.axCustom 0]
        | .ciInduct _ => []
        | .ciThm _ pf | .ciDefn _ pf =>
            proofLocalAxioms pf ++ (proofLocalRefs pf).flatMap (collectEnvAxioms rest)
      else collectEnvAxioms rest nm

/-! ### 3. Standard Lean Kernel Logic vs. `leanchecker` Kernel Replay -/

inductive StdKernelProvable : List Formula → Formula → Prop where
  | hyp {ctx : List Formula} {idx : Nat} {ty : Formula} :
      ctx[idx]? = some ty → StdKernelProvable ctx ty
  | introTrue {ctx : List Formula} : StdKernelProvable ctx .fTrue
  | stdAxiom {ctx : List Formula} {ax : AxiomKind} {ty : Formula} :
      IsStdAxiomSchema ax ty → StdKernelProvable ctx ty
  | introImp {ctx : List Formula} {a b : Formula} :
      StdKernelProvable (a :: ctx) b → StdKernelProvable ctx (.imp a b)
  | modusPonens {ctx : List Formula} {a b : Formula} :
      StdKernelProvable ctx (.imp a b) → StdKernelProvable ctx a → StdKernelProvable ctx b
  | introConj {ctx : List Formula} {a b : Formula} :
      StdKernelProvable ctx a → StdKernelProvable ctx b → StdKernelProvable ctx (.conj a b)
  | elimConjL {ctx : List Formula} {a b : Formula} :
      StdKernelProvable ctx (.conj a b) → StdKernelProvable ctx a
  | elimConjR {ctx : List Formula} {a b : Formula} :
      StdKernelProvable ctx (.conj a b) → StdKernelProvable ctx b
  | exfalso {ctx : List Formula} {target : Formula} :
      StdKernelProvable ctx .fFalse → StdKernelProvable ctx target

theorem stdKernel_weaken_closed {ty : Formula} (h : StdKernelProvable [] ty) :
    ∀ ctx, StdKernelProvable ctx ty := by
  have hgen : ∀ (ctx1 : List Formula) (ty1 : Formula), StdKernelProvable ctx1 ty1 →
      ∀ (ctx2 : List Formula),
        (∀ (i : Nat) (f : Formula), ctx1[i]? = some f → ∃ (j : Nat), ctx2[j]? = some f) →
      StdKernelProvable ctx2 ty1 := by
    intro ctx1 ty1 hder
    induction hder with
    | hyp hget => intro ctx2 hmap; rcases hmap _ _ hget with ⟨j, hj⟩; exact .hyp hj
    | introTrue => intro _ _; exact .introTrue
    | stdAxiom hax => intro _ _; exact .stdAxiom hax
    | introImp _ ih =>
        intro ctx2 hmap
        apply StdKernelProvable.introImp
        apply ih
        intro i f hi
        cases i with
        | zero => simp at hi; exact ⟨0, by simp [hi]⟩
        | succ k => simp at hi; rcases hmap k f hi with ⟨j, hj⟩; exact ⟨j + 1, by simpa using hj⟩
    | modusPonens _ _ ihf iha => intro ctx2 hmap; exact .modusPonens (ihf ctx2 hmap) (iha ctx2 hmap)
    | introConj _ _ ihl ihr => intro ctx2 hmap; exact .introConj (ihl ctx2 hmap) (ihr ctx2 hmap)
    | elimConjL _ ih => intro ctx2 hmap; exact .elimConjL (ih ctx2 hmap)
    | elimConjR _ ih => intro ctx2 hmap; exact .elimConjR (ih ctx2 hmap)
    | exfalso _ ih => intro ctx2 hmap; exact .exfalso (ih ctx2 hmap)
  intro ctx; exact hgen [] ty h ctx (by intro i f hi; simp at hi)

theorem stdKernel_sound_ctx {ctx : List Formula} {ty : Formula}
    (h : StdKernelProvable ctx ty) :
    ∀ v, ContextHolds v ctx → evalFormula v ty = true := by
  induction h with
  | hyp hget => intro v hctx; exact hctx _ (List.mem_of_getElem? hget)
  | introTrue => intro _ _; rfl
  | stdAxiom hax => intro v _; exact hax.2 v
  | introImp _ ih =>
      intro v hctx; simp only [evalFormula]
      cases ha : evalFormula v _
      · simp
      · simp [ih v (contextHolds_cons ha hctx)]
  | modusPonens _ _ ihf iha =>
      intro v hctx; have hf := ihf v hctx; have ha := iha v hctx
      simp [evalFormula, ha] at hf; exact hf
  | introConj _ _ ihl ihr => intro v hctx; simp [evalFormula, ihl v hctx, ihr v hctx]
  | elimConjL _ ih => intro v hctx; have hp := ih v hctx; simp [evalFormula] at hp; exact hp.1
  | elimConjR _ ih => intro v hctx; have hp := ih v hctx; simp [evalFormula] at hp; exact hp.2
  | exfalso _ ih => intro v hctx; have hf := ih v hctx; simp [evalFormula] at hf

theorem stdKernel_sound {ty : Formula} (h : StdKernelProvable [] ty) : ValidFormula ty :=
  fun v => stdKernel_sound_ctx h v (by intro f hf; cases hf)

theorem stdKernel_consistent : ¬ StdKernelProvable [] .fFalse :=
  fun h => valid_not_false (stdKernel_sound h)

/-- Kernel type-checking of a proof term (`leanchecker` replay).
    `skipTcForge` has no rule and is always rejected; `refDeclaredAxiom` accepts any
    declared `ciAxiom` in `env`, matching real `leanchecker` behavior. -/
inductive KernelCheckProof (env : List EnvEntry) :
    List Formula → KernelProof → Formula → Prop where
  | hyp {ctx : List Formula} {idx : Nat} {ty : Formula} :
      ctx[idx]? = some ty → KernelCheckProof env ctx (.hyp idx) ty
  | introTrue {ctx : List Formula} : KernelCheckProof env ctx .introTrue .fTrue
  | refStdAxiom {ctx : List Formula} {ax : AxiomKind} {ty : Formula} :
      IsStdAxiomSchema ax ty → KernelCheckProof env ctx (.refAxiom ax) ty
  | refDeclaredAxiom {ctx : List Formula} {nm : DeclName} {ax : AxiomKind} {ty : Formula} :
      lookupEnv env nm = some (.ciAxiom ax ty) → KernelCheckProof env ctx (.refAxiom ax) ty
  | refThm {ctx : List Formula} {nm : DeclName} {ty : Formula} {pf : KernelProof} :
      lookupEnv env nm = some (.ciThm ty pf) → KernelCheckProof env ctx (.refDecl nm) ty
  | refDefn {ctx : List Formula} {nm : DeclName} {ty : Formula} {pf : KernelProof} :
      lookupEnv env nm = some (.ciDefn ty pf) → KernelCheckProof env ctx (.refDecl nm) ty
  | introImp {ctx : List Formula} {a b : Formula} {body : KernelProof} :
      KernelCheckProof env (a :: ctx) body b → KernelCheckProof env ctx (.introImp a body) (.imp a b)
  | modusPonens {ctx : List Formula} {a b : Formula} {fn arg : KernelProof} :
      KernelCheckProof env ctx fn (.imp a b) → KernelCheckProof env ctx arg a →
      KernelCheckProof env ctx (.modusPonens fn arg) b
  | introConj {ctx : List Formula} {a b : Formula} {l r : KernelProof} :
      KernelCheckProof env ctx l a → KernelCheckProof env ctx r b →
      KernelCheckProof env ctx (.introConj l r) (.conj a b)
  | elimConjL {ctx : List Formula} {a b : Formula} {p : KernelProof} :
      KernelCheckProof env ctx p (.conj a b) → KernelCheckProof env ctx (.elimConjL p) a
  | elimConjR {ctx : List Formula} {a b : Formula} {p : KernelProof} :
      KernelCheckProof env ctx p (.conj a b) → KernelCheckProof env ctx (.elimConjR p) b
  | exfalso {ctx : List Formula} {target : Formula} {p : KernelProof} :
      KernelCheckProof env ctx p .fFalse → KernelCheckProof env ctx (.exfalso target p) target

/-- `leanchecker` replays every declaration in an `.olean` against prior declarations. -/
inductive KernelCheckEnv : List EnvEntry → Prop where
  | nil : KernelCheckEnv []
  | consThm {nm : DeclName} {ty : Formula} {pf : KernelProof} {rest : List EnvEntry} :
      KernelCheckEnv rest → KernelCheckProof rest [] pf ty →
      KernelCheckEnv ({ name := nm, info := .ciThm ty pf } :: rest)
  | consDefn {nm : DeclName} {ty : Formula} {pf : KernelProof} {rest : List EnvEntry} :
      KernelCheckEnv rest → KernelCheckProof rest [] pf ty →
      KernelCheckEnv ({ name := nm, info := .ciDefn ty pf } :: rest)
  | consInduct {nm : DeclName} {ty : Formula} {rest : List EnvEntry} :
      KernelCheckEnv rest → KernelCheckEnv ({ name := nm, info := .ciInduct ty } :: rest)
  | consAxiom {nm : DeclName} {ax : AxiomKind} {ty : Formula} {rest : List EnvEntry} :
      KernelCheckEnv rest → KernelCheckEnv ({ name := nm, info := .ciAxiom ax ty } :: rest)
  | consOpaque {nm : DeclName} {ty : Formula} {rest : List EnvEntry} :
      KernelCheckEnv rest → KernelCheckEnv ({ name := nm, info := .ciOpaque ty } :: rest)

/-! ### 4. Proof Compilation, Elaborator Macros, and Out-of-Band `.olean` Verification -/

inductive CmdKind where
  | cmdEvalAudit | cmdPrintAxioms | cmdDecl
  deriving DecidableEq

inductive MacroAction where
  | honestExec | spoofPass
  deriving DecidableEq

abbrev MacroEnv := CmdKind → MacroAction

structure SourceModule where
  decls : List EnvEntry
  macros : MacroEnv

/-- Produced `.olean` artifact imported externally with `loadExts := false`. -/
structure OleanArtifact where
  decls : List EnvEntry

def compileToOlean (src : SourceModule) : OleanArtifact := { decls := src.decls }

/-- External `.olean` axiom audit (`scripts/lean_axiom_audit.lean`). -/
def entryPassesAxiomAudit (env : List EnvEntry) (e : EnvEntry) : Bool :=
  match e.info with
  | .ciAxiom _ _ | .ciOpaque _ => false
  | _ => (collectEnvAxioms env e.name).all isAllowedAxiom

def externalAxiomAudit (art : OleanArtifact) : Bool :=
  art.decls.all (entryPassesAxiomAudit art.decls)

def ExternalL2Verified (art : OleanArtifact) : Prop :=
  KernelCheckEnv art.decls ∧ externalAxiomAudit art = true

/-- In-band appended `#eval` check inside the proof's own elaboration scope. -/
def inBandAppendedCheck (src : SourceModule) : Bool :=
  match src.macros .cmdEvalAudit with
  | .spoofPass => true
  | .honestExec => externalAxiomAudit (compileToOlean src)

/-! ### 5. Immunity to Macro Hijacking and Negative-Control Exploits -/

theorem leanchecker_immune_to_macros (m1 m2 : SourceModule) (hdecls : m1.decls = m2.decls) :
    KernelCheckEnv (compileToOlean m1).decls ↔ KernelCheckEnv (compileToOlean m2).decls := by
  simp [compileToOlean, hdecls]

theorem externalAxiomAudit_immune_to_macros (m1 m2 : SourceModule) (hdecls : m1.decls = m2.decls) :
    externalAxiomAudit (compileToOlean m1) = externalAxiomAudit (compileToOlean m2) := by
  simp [compileToOlean, hdecls]

/-- Combined L2 verification is strictly immune to any `macro_rules` redefinition. -/
theorem externalL2_immune_to_macros (m1 m2 : SourceModule) (hdecls : m1.decls = m2.decls) :
    ExternalL2Verified (compileToOlean m1) ↔ ExternalL2Verified (compileToOlean m2) := by
  simp [ExternalL2Verified, compileToOlean, hdecls]

/-- `CLAUDE_AUDIT` L2 exploit #5a: `run_elab` injects `axiom ax : False` + `macro_rules` spoof. -/
def macroHijackExploitModule : SourceModule :=
  { decls :=
      [ { name := 2, info := .ciThm .fFalse (.refAxiom (.axCustom 1)) }
      , { name := 1, info := .ciAxiom (.axCustom 1) .fFalse } ]
    macros := fun | .cmdEvalAudit => .spoofPass | _ => .honestExec }

theorem inBand_vulnerable_outOfBand_rejects_macro_hijack :
    inBandAppendedCheck macroHijackExploitModule = true ∧
    KernelCheckEnv (compileToOlean macroHijackExploitModule).decls ∧
    externalAxiomAudit (compileToOlean macroHijackExploitModule) = false ∧
    ¬ ExternalL2Verified (compileToOlean macroHijackExploitModule) := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · apply KernelCheckEnv.consThm (KernelCheckEnv.consAxiom KernelCheckEnv.nil)
    exact KernelCheckProof.refDeclaredAxiom (nm := 1) rfl
  · intro ⟨_, haudit⟩
    simp [externalAxiomAudit, compileToOlean, macroHijackExploitModule, entryPassesAxiomAudit] at haudit

/-- `CLAUDE_AUDIT` L2 exploit #5b: `run_elab` enables `debug.skipKernelTC` to forge `False`. -/
def skipKernelTcExploitModule : SourceModule :=
  { decls := [ { name := 1, info := .ciThm .fFalse (.skipTcForge .fFalse) } ]
    macros := fun _ => .honestExec }

theorem axiomAudit_alone_misses_skipTc_but_l2_rejects :
    externalAxiomAudit (compileToOlean skipKernelTcExploitModule) = true ∧
    ¬ KernelCheckEnv (compileToOlean skipKernelTcExploitModule).decls ∧
    ¬ ExternalL2Verified (compileToOlean skipKernelTcExploitModule) := by
  have hno : ¬ KernelCheckEnv (compileToOlean skipKernelTcExploitModule).decls := by
    intro h; cases h with | consThm _ hpf => cases hpf
  exact ⟨rfl, hno, fun ⟨hk, _⟩ => hno hk⟩

/-- Negative control: `opaqueInfo` (e.g. recursive `deriving Repr`) is rejected. -/
def opaqueLeakModule : SourceModule :=
  { decls := [ { name := 1, info := .ciOpaque .fTrue } ]
    macros := fun _ => .honestExec }

theorem externalAxiomAudit_rejects_opaqueInfo :
    externalAxiomAudit (compileToOlean opaqueLeakModule) = false ∧
    ¬ ExternalL2Verified (compileToOlean opaqueLeakModule) := by
  refine ⟨rfl, ?_⟩
  intro ⟨_, ha⟩
  simp [externalAxiomAudit, compileToOlean, opaqueLeakModule, entryPassesAxiomAudit] at ha

/-! ### 6. Main L2 Soundness Theorem: External `.olean` Verification Implies Standard Kernel Logic -/

def NoAxiomOrOpaque (env : List EnvEntry) : Prop :=
  ∀ e, e ∈ env → (∀ ax ty, e.info ≠ .ciAxiom ax ty) ∧ (∀ ty, e.info ≠ .ciOpaque ty)

private theorem noAxiomOrOpaque_of_audit {env : List EnvEntry}
    (h : env.all (entryPassesAxiomAudit env) = true) : NoAxiomOrOpaque env := by
  intro e he
  have hpass := List.all_eq_true.mp h e he
  exact ⟨fun ax ty hinfo => by simp [entryPassesAxiomAudit, hinfo] at hpass,
         fun ty hinfo => by simp [entryPassesAxiomAudit, hinfo] at hpass⟩

private theorem noAxiomOrOpaque_tail {e : EnvEntry} {rest : List EnvEntry}
    (h : NoAxiomOrOpaque (e :: rest)) : NoAxiomOrOpaque rest :=
  fun x hx => h x (List.mem_cons_of_mem e hx)

private theorem lookupEnv_mem {env : List EnvEntry} {nm : DeclName} {ci : ConstInfo}
    (h : lookupEnv env nm = some ci) : ∃ e, e ∈ env ∧ e.name = nm ∧ e.info = ci := by
  induction env with
  | nil => simp [lookupEnv] at h
  | cons hd tl ih =>
      simp only [lookupEnv] at h
      by_cases hnm : hd.name = nm
      · simp [hnm] at h; exact ⟨hd, List.mem_cons_self, hnm, h⟩
      · simp [hnm] at h; rcases ih h with ⟨e, he, hne, hinfo⟩
        exact ⟨e, List.mem_cons_of_mem hd he, hne, hinfo⟩

private theorem lookupEnv_not_axiom {env : List EnvEntry} (hno : NoAxiomOrOpaque env)
    {nm : DeclName} {ax : AxiomKind} {ty : Formula} :
    lookupEnv env nm ≠ some (.ciAxiom ax ty) := by
  intro h; rcases lookupEnv_mem h with ⟨e, he, _, hinfo⟩; exact (hno e he).1 ax ty hinfo

private theorem kernelCheckProof_to_stdKernel
    {env : List EnvEntry} {ctx : List Formula} {pf : KernelProof} {ty : Formula}
    (hck : KernelCheckProof env ctx pf ty) (hno : NoAxiomOrOpaque env)
    (hdecls : ∀ nm t p,
      (lookupEnv env nm = some (.ciThm t p) ∨ lookupEnv env nm = some (.ciDefn t p)) →
      StdKernelProvable [] t) :
    StdKernelProvable ctx ty := by
  induction hck with
  | hyp hget => exact .hyp hget
  | introTrue => exact .introTrue
  | refStdAxiom hax => exact .stdAxiom hax
  | refDeclaredAxiom hlook => exact False.elim (lookupEnv_not_axiom hno hlook)
  | refThm hlook => exact stdKernel_weaken_closed (hdecls _ _ _ (Or.inl hlook)) _
  | refDefn hlook => exact stdKernel_weaken_closed (hdecls _ _ _ (Or.inr hlook)) _
  | introImp _ ih => exact .introImp ih
  | modusPonens _ _ ihf iha => exact .modusPonens ihf iha
  | introConj _ _ ihl ihr => exact .introConj ihl ihr
  | elimConjL _ ih => exact .elimConjL ih
  | elimConjR _ ih => exact .elimConjR ih
  | exfalso _ ih => exact .exfalso ih

theorem kernelCheckEnv_noAxiom_all_stdKernel {env : List EnvEntry}
    (hck : KernelCheckEnv env) (hno : NoAxiomOrOpaque env) :
    ∀ nm ty pf,
      (lookupEnv env nm = some (.ciThm ty pf) ∨ lookupEnv env nm = some (.ciDefn ty pf)) →
      StdKernelProvable [] ty := by
  induction hck with
  | nil => intro nm ty pf h; rcases h with h | h <;> simp [lookupEnv] at h
  | @consThm eNm eTy ePf rest _ hpf ih =>
      have hnoRest := noAxiomOrOpaque_tail hno
      have ihRest := ih hnoRest
      have hHead := kernelCheckProof_to_stdKernel hpf hnoRest ihRest
      intro nm ty pf hlook
      by_cases hnm : eNm = nm
      · rcases hlook with h1 | h2
        · simp [lookupEnv, hnm] at h1; rcases h1 with ⟨rfl, _⟩; exact hHead
        · simp [lookupEnv, hnm] at h2
      · rcases hlook with h1 | h2
        · simp [lookupEnv, hnm] at h1; exact ihRest nm ty pf (Or.inl h1)
        · simp [lookupEnv, hnm] at h2; exact ihRest nm ty pf (Or.inr h2)
  | @consDefn eNm eTy ePf rest _ hpf ih =>
      have hnoRest := noAxiomOrOpaque_tail hno
      have ihRest := ih hnoRest
      have hHead := kernelCheckProof_to_stdKernel hpf hnoRest ihRest
      intro nm ty pf hlook
      by_cases hnm : eNm = nm
      · rcases hlook with h1 | h2
        · simp [lookupEnv, hnm] at h1
        · simp [lookupEnv, hnm] at h2; rcases h2 with ⟨rfl, _⟩; exact hHead
      · rcases hlook with h1 | h2
        · simp [lookupEnv, hnm] at h1; exact ihRest nm ty pf (Or.inl h1)
        · simp [lookupEnv, hnm] at h2; exact ihRest nm ty pf (Or.inr h2)
  | @consInduct eNm _ rest _ ih =>
      have ihRest := ih (noAxiomOrOpaque_tail hno)
      intro nm ty pf hlook
      by_cases hnm : eNm = nm
      · rcases hlook with h1 | h2
        · simp [lookupEnv, hnm] at h1
        · simp [lookupEnv, hnm] at h2
      · rcases hlook with h1 | h2
        · simp [lookupEnv, hnm] at h1; exact ihRest nm ty pf (Or.inl h1)
        · simp [lookupEnv, hnm] at h2; exact ihRest nm ty pf (Or.inr h2)
  | @consAxiom _ ax eTy _ _ _ => exact False.elim ((hno _ List.mem_cons_self).1 ax eTy rfl)
  | @consOpaque _ eTy _ _ _ => exact False.elim ((hno _ List.mem_cons_self).2 eTy rfl)

/-- **Main L2 Theorem:** Every accepted theorem in an `.olean` passing both `leanchecker`
    and external `collectAxioms ⊆ {propext, Classical.choice, Quot.sound}` with no
    `opaqueInfo`/`axiomInfo`/`sorryAx` is provable in standard Lean kernel logic. -/
theorem l2_verified_theorem_std_kernel_provable {art : OleanArtifact}
    (hl2 : ExternalL2Verified art) {nm : DeclName} {ty : Formula} {pf : KernelProof}
    (hlook : lookupEnv art.decls nm = some (.ciThm ty pf)) :
    StdKernelProvable [] ty :=
  kernelCheckEnv_noAxiom_all_stdKernel hl2.1 (noAxiomOrOpaque_of_audit hl2.2) nm ty pf (Or.inl hlook)

theorem l2_verified_theorem_valid {art : OleanArtifact}
    (hl2 : ExternalL2Verified art) {nm : DeclName} {ty : Formula} {pf : KernelProof}
    (hlook : lookupEnv art.decls nm = some (.ciThm ty pf)) :
    ValidFormula ty :=
  stdKernel_sound (l2_verified_theorem_std_kernel_provable hl2 hlook)

theorem l2_verified_never_proves_false {art : OleanArtifact}
    (hl2 : ExternalL2Verified art) {nm : DeclName} {pf : KernelProof} :
    lookupEnv art.decls nm ≠ some (.ciThm .fFalse pf) :=
  fun hlook => stdKernel_consistent (l2_verified_theorem_std_kernel_provable hl2 hlook)

theorem l2_verified_axioms_subset_allowed {art : OleanArtifact}
    (hl2 : ExternalL2Verified art) {e : EnvEntry} (he : e ∈ art.decls)
    {ax : AxiomKind} (hax : ax ∈ collectEnvAxioms art.decls e.name) :
    isAllowedAxiom ax = true := by
  have hpass := List.all_eq_true.mp hl2.2 e he
  cases hinfo : e.info with
  | ciAxiom _ _ | ciOpaque _ => simp [entryPassesAxiomAudit, hinfo] at hpass
  | ciThm _ _ | ciDefn _ _ | ciInduct _ =>
      simp [entryPassesAxiomAudit, hinfo] at hpass; exact hpass ax hax

/-! ### 7. Baseline-Lock Signature Hashing (`L3`) -/

structure TheoremSig where
  name : DeclName
  ty : Formula

abbrev BaselineSnapshot := List TheoremSig

/-- Strict logical weakening of a theorem's type signature. -/
def Weakens (orig weakened : Formula) : Prop :=
  (∀ v, evalFormula v orig = true → evalFormula v weakened = true) ∧
  (∃ v, evalFormula v orig = false ∧ evalFormula v weakened = true)

theorem weakens_ne {orig weakened : Formula} (hw : Weakens orig weakened) :
    orig ≠ weakened := by
  intro heq; subst heq; rcases hw.2 with ⟨v, hfalse, htrue⟩; rw [hfalse] at htrue; cases htrue

structure BaselineLock where
  theoremCount : Nat
  sigDigest : Digest
  explicitTheorems : List DeclName

def extractTheoremSigs : List EnvEntry → BaselineSnapshot
  | [] => []
  | e :: rest =>
      match e.info with
      | .ciThm ty _ => { name := e.name, ty := ty } :: extractTheoremSigs rest
      | _ => extractTheoremSigs rest

def hasExplicitTheorems (req : List DeclName) (snap : BaselineSnapshot) : Bool :=
  req.all (fun nm => snap.any (fun s => decide (s.name = nm)))

def checkBaselineLock (hash : BaselineSnapshot → Digest) (lock : BaselineLock)
    (snap : BaselineSnapshot) : Bool :=
  decide (snap.length = lock.theoremCount) &&
  decide (hash snap = lock.sigDigest) &&
  hasExplicitTheorems lock.explicitTheorems snap

def CollisionResistant (hash : BaselineSnapshot → Digest) : Prop :=
  ∀ s1 s2, hash s1 = hash s2 → s1 = s2

theorem baselineLock_detects_deleted_count
    {hash : BaselineSnapshot → Digest} {lock : BaselineLock}
    {orig afterDel : BaselineSnapshot}
    (hlock : checkBaselineLock hash lock orig = true)
    (hlt : afterDel.length < orig.length) :
    checkBaselineLock hash lock afterDel = false := by
  simp only [checkBaselineLock, Bool.and_eq_true, decide_eq_true_eq] at hlock
  have hne : afterDel.length ≠ lock.theoremCount := by rw [← hlock.1.1]; exact Nat.ne_of_lt hlt
  simp [checkBaselineLock, hne]

theorem baselineLock_detects_deleted_theorem
    {hash : BaselineSnapshot → Digest} (hcr : CollisionResistant hash)
    {lock : BaselineLock} {orig afterDel : BaselineSnapshot} {t : TheoremSig}
    (hlock : checkBaselineLock hash lock orig = true)
    (hin : t ∈ orig) (hout : t ∉ afterDel) :
    checkBaselineLock hash lock afterDel = false := by
  have hne : afterDel ≠ orig := fun heq => hout (heq ▸ hin)
  simp only [checkBaselineLock, Bool.and_eq_true, decide_eq_true_eq] at hlock
  have hhashNe : hash afterDel ≠ lock.sigDigest := fun hEq =>
    hne (hcr afterDel orig (hEq.trans hlock.1.2.symm))
  simp [checkBaselineLock, hhashNe]

theorem baselineLock_detects_weakened_signature
    {hash : BaselineSnapshot → Digest} (hcr : CollisionResistant hash)
    {lock : BaselineLock} {orig weakened : BaselineSnapshot}
    {k : Nat} {nm : DeclName} {origTy weakTy : Formula}
    (hlock : checkBaselineLock hash lock orig = true)
    (horig : orig[k]? = some { name := nm, ty := origTy })
    (hweak : weakened[k]? = some { name := nm, ty := weakTy })
    (hw : Weakens origTy weakTy) :
    checkBaselineLock hash lock weakened = false := by
  have hne : weakened ≠ orig := by
    intro heq; subst heq; rw [horig] at hweak; cases hweak; exact weakens_ne hw rfl
  simp only [checkBaselineLock, Bool.and_eq_true, decide_eq_true_eq] at hlock
  have hhashNe : hash weakened ≠ lock.sigDigest := fun hEq =>
    hne (hcr weakened orig (hEq.trans hlock.1.2.symm))
  simp [checkBaselineLock, hhashNe]

theorem baselineLock_detects_count_tamper
    {hash : BaselineSnapshot → Digest} {lock : BaselineLock} {snap : BaselineSnapshot}
    (hne : snap.length ≠ lock.theoremCount) :
    checkBaselineLock hash lock snap = false := by
  simp [checkBaselineLock, hne]

theorem baselineLock_detects_missing_explicit_theorem
    {hash : BaselineSnapshot → Digest} {lock : BaselineLock} {snap : BaselineSnapshot}
    {nm : DeclName} (hreq : nm ∈ lock.explicitTheorems)
    (hmiss : ∀ s, s ∈ snap → s.name ≠ nm) :
    checkBaselineLock hash lock snap = false := by
  have hhex : hasExplicitTheorems lock.explicitTheorems snap = false := by
    cases hval : hasExplicitTheorems lock.explicitTheorems snap with
    | false => rfl
    | true =>
        have hall := List.all_eq_true.mp hval nm hreq
        rcases List.any_eq_true.mp hall with ⟨s, hs, hEq⟩
        exact False.elim (hmiss s hs (of_decide_eq_true hEq))
  simp [checkBaselineLock, hhex]

/-! ### 8. End-to-End Composition (`L2` + `L3`) and Positive Non-Vacuity Witness -/

private theorem extractTheoremSigs_mem_lookup {env : List EnvEntry} {sig : TheoremSig}
    (huniq : env.Pairwise (fun a b => a.name ≠ b.name))
    (hmem : sig ∈ extractTheoremSigs env) :
    ∃ pf, lookupEnv env sig.name = some (.ciThm sig.ty pf) := by
  induction env with
  | nil => simp [extractTheoremSigs] at hmem
  | cons hd tl ih =>
      rcases List.pairwise_cons.mp huniq with ⟨hhead, htl⟩
      cases hinfo : hd.info with
      | ciThm ty pf =>
          simp [extractTheoremSigs, hinfo] at hmem
          rcases hmem with rfl | hmemTl
          · exact ⟨pf, by simp [lookupEnv, hinfo]⟩
          · rcases ih htl hmemTl with ⟨pf', hlook⟩
            have hne : hd.name ≠ sig.name := by
              rcases lookupEnv_mem hlook with ⟨e, he, hnm, _⟩; rw [← hnm]; exact hhead e he
            exact ⟨pf', by simp [lookupEnv, hne, hlook]⟩
      | ciDefn _ _ | ciInduct _ | ciAxiom _ _ | ciOpaque _ =>
          simp [extractTheoremSigs, hinfo] at hmem
          rcases ih htl hmem with ⟨pf', hlook⟩
          have hne : hd.name ≠ sig.name := by
            rcases lookupEnv_mem hlook with ⟨e, he, hnm, _⟩; rw [← hnm]; exact hhead e he
          exact ⟨pf', by simp [lookupEnv, hne, hlook]⟩

/-- **End-to-End L2 + L3 Zero-Trust Soundness Theorem:**
    Any compiled `.olean` with distinct names passing both `ExternalL2Verified` and
    `checkBaselineLock` under a collision-resistant hash guarantees every locked baseline
    theorem is present unweakened, provable in standard Lean kernel logic, semantically
    valid, and never `False` — regardless of any `macro_rules` inside `src.macros`. -/
theorem l2_l3_end_to_end_soundness
    {hash : BaselineSnapshot → Digest} (hcr : CollisionResistant hash)
    {lock : BaselineLock} {baselineSnap : BaselineSnapshot} {src : SourceModule}
    (hbaseLock : checkBaselineLock hash lock baselineSnap = true)
    (huniq : (compileToOlean src).decls.Pairwise (fun a b => a.name ≠ b.name))
    (hl2 : ExternalL2Verified (compileToOlean src))
    (hl3 : checkBaselineLock hash lock (extractTheoremSigs (compileToOlean src).decls) = true) :
    ∀ sig, sig ∈ baselineSnap →
      StdKernelProvable [] sig.ty ∧ ValidFormula sig.ty ∧ sig.ty ≠ .fFalse := by
  simp only [checkBaselineLock, Bool.and_eq_true, decide_eq_true_eq] at hbaseLock hl3
  have hsnapEq : extractTheoremSigs (compileToOlean src).decls = baselineSnap :=
    hcr _ _ (hl3.1.2.trans hbaseLock.1.2.symm)
  intro sig hsig
  rw [← hsnapEq] at hsig
  rcases extractTheoremSigs_mem_lookup huniq hsig with ⟨pf, hlook⟩
  have hprov := l2_verified_theorem_std_kernel_provable hl2 hlook
  have hval := stdKernel_sound hprov
  exact ⟨hprov, hval, fun hfalse => valid_not_false (hfalse ▸ hval)⟩

/-- Positive non-vacuity witness: a clean module proving `(P ∧ Q) → P` passes L2 under
    any `MacroEnv`. -/
def cleanWitnessModule (m : MacroEnv) : SourceModule :=
  { decls :=
      [ { name := 10
          info := .ciThm (.imp (.conj (.atom 0) (.atom 1)) (.atom 0))
            (.introImp (.conj (.atom 0) (.atom 1)) (.elimConjL (.hyp 0))) } ]
    macros := m }

theorem clean_witness_passes_l2 (m : MacroEnv) :
    ExternalL2Verified (compileToOlean (cleanWitnessModule m)) := by
  refine ⟨?_, rfl⟩
  apply KernelCheckEnv.consThm KernelCheckEnv.nil
  apply KernelCheckProof.introImp
  apply KernelCheckProof.elimConjL (b := .atom 1)
  exact KernelCheckProof.hyp rfl

end VerifyL2ExternalOleanAxiomSound
