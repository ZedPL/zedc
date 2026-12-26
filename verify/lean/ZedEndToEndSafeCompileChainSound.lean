/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  End-to-End Zed Verified Compilation Chain
  (Lex -> Parse -> Check -> Perceus -> Opt -> Codegen -> Link)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZedEndToEndSafeCompileChainSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing end-to-end semantic preservation and
  memory safety across all seven stages of the Zed compilation pipeline:

    1. Lex (`lex` / `renderToks`):
       Deterministic character-stream tokenization with exact round-trip soundness
       for all token streams (`lex (renderToks ts) = .ok ts`).
    2. Parse (`parse` / `emitToks`):
       Deterministic LL(1) recursive-descent parser requiring complete token
       consumption, with exact AST round-trip (`parse (emitToks e) = .ok e`) and
       composed Lex+Parse round-trip (`lex_parse_roundtrip`).
    3. Check (`typeCheck` / `evalSrc`):
       Static type checking for scalar (`Int`, `Bool`) and Perceus-managed heap
       box (`Box`) types, with progress, type preservation, and heap-monotonicity
       soundness (`check_sound_progress_preservation`).
    4. Perceus (`elabPerceus` / `evalPerceus`):
       Owned-by-default reference-counting elaboration inserting explicit `dup`
       and `drop` operations. Establishes exact per-address RC conservation
       (`rc(a) = envBoxCount ρ a + valBoxCount v a`), exact value and trace
       equivalence with source semantics, zero use-after-free, zero double-free,
       and zero memory leaks at program exit (`totalRC ph = 0`).
    5. Opt (`optPExpr`):
       Purity-guarded IR optimization pass performing constant folding, algebraic
       simplifications (`x + 0`, `0 + x`, `x - 0`, `x * 1`, `1 * x`, and purity-
       guarded `x * 0` / `0 * x`), and dead-branch elimination, proven to preserve
       exact Perceus evaluation (value, heap, RC counts, and observable trace).
    6. Codegen (`codegenObj` / `runObjSteps`):
       Lowering of optimized Perceus IR to a flat linear object-code stream with
       relative PC jumps (`oJmpFalse`, `oJmp`), lexical frame bindings, and
       symbolic Zed runtime call sites (`oCallSym`), proven sound via exact
       multi-step forward simulation (`codegen_sound`).
    7. Link (`linkObject` / `runExecSteps`):
       Symbol resolution and relocation patching of all symbolic runtime calls to
       injective concrete runtime entry addresses (`xCallAddr`), proven to leave
       zero unresolved symbols and preserve exact machine execution (`link_sound`).
    8. Master End-to-End Theorem (`master_zed_end_to_end_safe_compile_chain_soundness`):
       Composes all 7 stages into a single end-to-end soundness and completeness
       theorem from raw source characters to linked executable execution.
    9. Concrete Negative-Control Counterexample Theorems (`¬ ...`):
       Six refutation theorems proving that violating Lex/Parse precedence,
       bypassing Check, omitting Perceus `dup` (UAF) or `drop` (leak), dropping
       the Opt purity guard (lost observable effect), or corrupting Link symbol
       resolution/aliasing breaks soundness or memory safety.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZedEndToEndSafeCompileChainSound.lean
-/

namespace ZedVerify.ZedEndToEndSafeCompileChainSound

/-! ============================================================================
    Part 1: Shared Core Types, Values, Operators & Observable Traces
    ============================================================================ -/

inductive Ty where
  | tInt
  | tBool
  | tBox
  deriving DecidableEq, Repr

inductive BinOp where
  | add
  | sub
  | mul
  deriving DecidableEq, Repr

def evalBinOp : BinOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b

inductive Val where
  | vInt (n : Int)
  | vBool (b : Bool)
  | vBox (addr : Nat)
  deriving DecidableEq, Repr

inductive ObsEvent where
  | emit (n : Int)
  deriving DecidableEq, Repr

/-! ============================================================================
    Part 2: Stage 1 — Lexer (`Lex`) & Token Round-Trip Soundness
    ============================================================================ -/

inductive Tok where
  | tkInt (n : Nat)
  | tkBool (b : Bool)
  | tkVar (id : Nat)
  | tkLet
  | tkIn
  | tkBox
  | tkUnbox
  | tkEmit
  | tkIf
  | tkThen
  | tkElse
  | tkPlus
  | tkMinus
  | tkStar
  | tkEq
  | tkLParen
  | tkRParen
  deriving DecidableEq, Repr

inductive LexErr where
  | unknownToken (chars : List Char)
  deriving DecidableEq, Repr

def natToDigitsAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, n, acc =>
    let d := Char.ofNat ('0'.toNat + (n % 10))
    natToDigitsAux fuel (n / 10) (d :: acc)

def natToChars (n : Nat) : List Char :=
  if n == 0 then ['0'] else natToDigitsAux (n + 1) n []

def parseDigitsAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if '0' ≤ c ∧ c ≤ '9' then
      parseDigitsAux cs (acc * 10 + (c.toNat - '0'.toNat))
    else
      none

def parseNatChars : List Char → Option Nat
  | [] => none
  | c :: cs =>
    if '0' ≤ c ∧ c ≤ '9' then
      parseDigitsAux cs (c.toNat - '0'.toNat)
    else
      none

def renderTok : Tok → List Char
  | .tkInt n => natToChars n
  | .tkBool true => ['t', 'r', 'u', 'e']
  | .tkBool false => ['f', 'a', 'l', 's', 'e']
  | .tkVar id => 'v' :: natToChars id
  | .tkLet => ['l', 'e', 't']
  | .tkIn => ['i', 'n']
  | .tkBox => ['b', 'o', 'x']
  | .tkUnbox => ['u', 'n', 'b', 'o', 'x']
  | .tkEmit => ['e', 'm', 'i', 't']
  | .tkIf => ['i', 'f']
  | .tkThen => ['t', 'h', 'e', 'n']
  | .tkElse => ['e', 'l', 's', 'e']
  | .tkPlus => ['+']
  | .tkMinus => ['-']
  | .tkStar => ['*']
  | .tkEq => ['=']
  | .tkLParen => ['(']
  | .tkRParen => [')']

def renderToks : List Tok → List Char
  | [] => []
  | [t] => renderTok t
  | t :: ts => renderTok t ++ [' '] ++ renderToks ts

def lexWord (w : List Char) : Except LexErr Tok :=
  match w with
  | ['t', 'r', 'u', 'e'] => .ok (.tkBool true)
  | ['f', 'a', 'l', 's', 'e'] => .ok (.tkBool false)
  | ['l', 'e', 't'] => .ok .tkLet
  | ['i', 'n'] => .ok .tkIn
  | ['b', 'o', 'x'] => .ok .tkBox
  | ['u', 'n', 'b', 'o', 'x'] => .ok .tkUnbox
  | ['e', 'm', 'i', 't'] => .ok .tkEmit
  | ['i', 'f'] => .ok .tkIf
  | ['t', 'h', 'e', 'n'] => .ok .tkThen
  | ['e', 'l', 's', 'e'] => .ok .tkElse
  | ['+'] => .ok .tkPlus
  | ['-'] => .ok .tkMinus
  | ['*'] => .ok .tkStar
  | ['='] => .ok .tkEq
  | ['('] => .ok .tkLParen
  | [')'] => .ok .tkRParen
  | 'v' :: ds =>
    match parseNatChars ds with
    | some id => .ok (.tkVar id)
    | none => .error (.unknownToken w)
  | ds =>
    match parseNatChars ds with
    | some n => .ok (.tkInt n)
    | none => .error (.unknownToken w)

def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\n' || c == '\t'

def splitWordsAux : List Char → List Char → List (List Char)
  | [], [] => []
  | [], cur => [cur.reverse]
  | c :: cs, cur =>
    if isWsChar c then
      match cur with
      | [] => splitWordsAux cs []
      | _ => cur.reverse :: splitWordsAux cs []
    else
      splitWordsAux cs (c :: cur)

def splitWords (cs : List Char) : List (List Char) :=
  splitWordsAux cs []

def lexWords : List (List Char) → Except LexErr (List Tok)
  | [] => .ok []
  | w :: ws =>
    match lexWord w with
    | .ok t =>
      match lexWords ws with
      | .ok ts => .ok (t :: ts)
      | .error e => .error e
    | .error e => .error e

def lex (src : List Char) : Except LexErr (List Tok) :=
  lexWords (splitWords src)

/-! Helper lemmas for decimal digit encoding/decoding round-trip -/

private theorem digit_char_bounds (d : Nat) (hd : d < 10) :
    '0' ≤ Char.ofNat ('0'.toNat + d) ∧ Char.ofNat ('0'.toNat + d) ≤ '9' ∧
    (Char.ofNat ('0'.toNat + d)).toNat - '0'.toNat = d := by
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

private theorem digit_char_not_ws (d : Nat) (hd : d < 10) :
    Char.ofNat ('0'.toNat + d) ≠ ' ' ∧
    Char.ofNat ('0'.toNat + d) ≠ '\n' ∧
    Char.ofNat ('0'.toNat + d) ≠ '\t' := by
  match d, hd with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => decide

private theorem natToDigitsAux_nonempty_and_parse (fuel n : Nat) (acc : List Char)
    (hfuel : n < fuel) (hn : 0 < n) :
    ∃ d ds, natToDigitsAux fuel n acc = d :: ds ∧
      ('0' ≤ d ∧ d ≤ '9') ∧
      parseDigitsAux (d :: ds) 0 = parseDigitsAux acc n := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ f ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hmod : (m + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
      have hbd := digit_char_bounds ((m + 1) % 10) hmod
      by_cases hdiv : (m + 1) / 10 = 0
      · refine ⟨Char.ofNat ('0'.toNat + (m + 1) % 10), acc, ?_, ⟨hbd.1, hbd.2.1⟩, ?_⟩
        · simp [natToDigitsAux, hdiv]
          cases f <;> rfl
        · simp only [parseDigitsAux, hbd.1, hbd.2.1, and_self, ite_true, hbd.2.2]
          have heq : 0 * 10 + (m + 1) % 10 = m + 1 := by omega
          rw [heq]
      · have hpos : 0 < (m + 1) / 10 := by omega
        have hlt : (m + 1) / 10 < f := by omega
        have ⟨d, ds, hrec, hd, hparse⟩ :=
          ih ((m + 1) / 10) (Char.ofNat ('0'.toNat + (m + 1) % 10) :: acc) hlt hpos
        refine ⟨d, ds, ?_, hd, ?_⟩
        · simpa [natToDigitsAux] using hrec
        · rw [hparse]
          simp only [parseDigitsAux, hbd.1, hbd.2.1, and_self, ite_true, hbd.2.2]
          have heq : (m + 1) / 10 * 10 + (m + 1) % 10 = m + 1 := by omega
          rw [heq]

private theorem natToChars_parse (n : Nat) : parseNatChars (natToChars n) = some n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos : 0 < n := by omega
    have hlt : n < n + 1 := by omega
    have ⟨d, ds, heq, hd, hparse⟩ := natToDigitsAux_nonempty_and_parse (n + 1) n [] hlt hpos
    have hne : (n == 0) = false := by
      cases n with
      | zero => contradiction
      | succ _ => rfl
    have hparse' : parseDigitsAux ds (d.toNat - '0'.toNat) = some n := by
      simpa [parseDigitsAux, hd.1, hd.2] using hparse
    simp only [natToChars, hne, Bool.false_eq_true, ite_false, heq,
      parseNatChars, hd.1, hd.2, and_self, ite_true]
    exact hparse'

private theorem natToDigitsAux_no_ws (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, c ≠ ' ' ∧ c ≠ '\n' ∧ c ≠ '\t') :
    ∀ c ∈ natToDigitsAux fuel n acc, c ≠ ' ' ∧ c ≠ '\n' ∧ c ≠ '\t' := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ f ih =>
    cases n with
    | zero => exact hacc
    | succ m =>
      simp only [natToDigitsAux]
      apply ih
      intro c hc
      cases hc with
      | head => exact digit_char_not_ws _ (Nat.mod_lt _ (by omega))
      | tail _ hmem => exact hacc c hmem

private theorem natToChars_no_ws (n : Nat) :
    ∀ c ∈ natToChars n, c ≠ ' ' ∧ c ≠ '\n' ∧ c ≠ '\t' := by
  by_cases h0 : n = 0
  · subst h0; intro c hc; simp [natToChars] at hc; subst hc; decide
  · have hne : (n == 0) = false := by cases n <;> simp_all
    simp only [natToChars, hne]
    exact natToDigitsAux_no_ws (n + 1) n [] (fun _ h => nomatch h)

private theorem natToChars_nonempty (n : Nat) : natToChars n ≠ [] := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos : 0 < n := by omega
    have ⟨d, ds, heq, _, _⟩ := natToDigitsAux_nonempty_and_parse (n + 1) n [] (by omega) hpos
    have hne : (n == 0) = false := by cases n <;> simp_all
    simp [natToChars, hne, heq]

private theorem natToChars_first_digit (n : Nat) :
    ∃ d ds, natToChars n = d :: ds ∧ '0' ≤ d ∧ d ≤ '9' := by
  by_cases h0 : n = 0
  · subst h0; exact ⟨'0', [], rfl, by decide, by decide⟩
  · have hpos : 0 < n := by omega
    have ⟨d, ds, heq, hd, _⟩ := natToDigitsAux_nonempty_and_parse (n + 1) n [] (by omega) hpos
    have hne : (n == 0) = false := by cases n <;> simp_all
    exact ⟨d, ds, by simp [natToChars, hne, heq], hd.1, hd.2⟩

private theorem renderTok_nonempty_no_ws (t : Tok) :
    renderTok t ≠ [] ∧ ∀ c ∈ renderTok t, c ≠ ' ' ∧ c ≠ '\n' ∧ c ≠ '\t' := by
  cases t with
  | tkInt n => exact ⟨natToChars_nonempty n, natToChars_no_ws n⟩
  | tkVar id =>
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    intro c hc
    cases hc with
    | head => decide
    | tail _ hm => exact natToChars_no_ws id c hm
  | tkBool b => cases b <;> decide
  | tkLet | tkIn | tkBox | tkUnbox | tkEmit | tkIf | tkThen | tkElse
  | tkPlus | tkMinus | tkStar | tkEq | tkLParen | tkRParen => decide

private theorem splitWordsAux_cons_nonws (c : Char) (rest cur : List Char)
    (h1 : c ≠ ' ') (h2 : c ≠ '\n') (h3 : c ≠ '\t') :
    splitWordsAux (c :: rest) cur = splitWordsAux rest (c :: cur) := by
  have hws : isWsChar c = false := by
    simp only [isWsChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨h1, h2⟩, h3⟩
  simp [splitWordsAux, hws]

private theorem splitWordsAux_no_ws_prefix (w rest cur : List Char)
    (hnows : ∀ c ∈ w, c ≠ ' ' ∧ c ≠ '\n' ∧ c ≠ '\t') :
    splitWordsAux (w ++ rest) cur = splitWordsAux rest (w.reverse ++ cur) := by
  induction w generalizing cur with
  | nil => simp
  | cons c cs ih =>
    have hc := hnows c (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x ≠ ' ' ∧ x ≠ '\n' ∧ x ≠ '\t' :=
      fun x hx => hnows x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append, splitWordsAux_cons_nonws c (cs ++ rest) cur hc.1 hc.2.1 hc.2.2,
      ih (c :: cur) hcs]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitWords_renderToks (ts : List Tok) :
    splitWords (renderToks ts) = ts.map renderTok := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    cases rest with
    | nil =>
      simp only [renderToks, splitWords, List.map]
      have ⟨hne, hnows⟩ := renderTok_nonempty_no_ws t
      have h1 := splitWordsAux_no_ws_prefix (renderTok t) [] [] hnows
      simp only [List.append_nil] at h1
      rw [h1]
      cases hrev : (renderTok t).reverse with
      | nil =>
        have : renderTok t = [] := by
          have := congrArg List.reverse hrev
          simpa using this
        exact absurd this hne
      | cons c cs =>
        simp [splitWordsAux, ← hrev]
    | cons t2 rest2 =>
      simp only [renderToks, List.map]
      unfold splitWords
      have ⟨hne, hnows⟩ := renderTok_nonempty_no_ws t
      rw [List.append_assoc, splitWordsAux_no_ws_prefix (renderTok t) _ [] hnows]
      simp only [List.append_nil]
      cases hrev : (renderTok t).reverse with
      | nil =>
        have : renderTok t = [] := by
          have := congrArg List.reverse hrev
          simpa using this
        exact absurd this hne
      | cons c cs =>
        simp only [List.cons_append, List.nil_append, splitWordsAux,
          isWsChar, beq_self_eq_true, Bool.true_or, ite_true]
        rw [← hrev, List.reverse_reverse]
        have ih' : splitWordsAux (renderToks (t2 :: rest2)) [] =
            renderTok t2 :: rest2.map renderTok := ih
        simpa [renderToks] using congrArg (renderTok t :: ·) ih'

private theorem lexWord_renderTok (t : Tok) : lexWord (renderTok t) = .ok t := by
  cases t with
  | tkInt n =>
    have ⟨d, ds, heq, hd1, hd2⟩ := natToChars_first_digit n
    have hparse := natToChars_parse n
    have hd_ne : d ≠ 't' ∧ d ≠ 'f' ∧ d ≠ 'l' ∧ d ≠ 'i' ∧ d ≠ 'b' ∧ d ≠ 'u' ∧
                 d ≠ 'e' ∧ d ≠ '+' ∧ d ≠ '-' ∧ d ≠ '*' ∧ d ≠ '=' ∧ d ≠ '(' ∧
                 d ≠ ')' ∧ d ≠ 'v' := by
      have hlo : 48 ≤ d.toNat := hd1
      have hhi : d.toNat ≤ 57 := hd2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; subst h; simp at hlo hhi)
    simp only [renderTok]
    rw [heq] at hparse ⊢
    unfold lexWord
    split
    all_goals first
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.2.2.2.2.2.1)
      | (rename_i h; injection h with h1; exact absurd h1 hd_ne.2.2.2.2.2.2.2.2.2.2.2.2.2)
      | (simp [hparse])
  | tkVar id =>
    simp [renderTok, lexWord, natToChars_parse]
  | tkBool b => cases b <;> rfl
  | tkLet | tkIn | tkBox | tkUnbox | tkEmit | tkIf | tkThen | tkElse
  | tkPlus | tkMinus | tkStar | tkEq | tkLParen | tkRParen => rfl

/-- **Stage 1 (Lex) Soundness**: Lexing the rendered form of any token stream
    recovers the exact token stream with zero boundary drift or splitting. -/
theorem lex_renderToks_roundtrip (ts : List Tok) :
    lex (renderToks ts) = .ok ts := by
  unfold lex
  rw [splitWords_renderToks]
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp [lexWords, lexWord_renderTok, ih]

/-- **Stage 1 (Lex) Determinism**: Lexing is a deterministic pure function. -/
theorem lex_deterministic (src : List Char) (ts1 ts2 : List Tok)
    (h1 : lex src = .ok ts1) (h2 : lex src = .ok ts2) : ts1 = ts2 := by
  rw [h1] at h2
  injection h2

/-! ============================================================================
    Part 3: Stage 2 — Parser (`Parse`) & AST Round-Trip Soundness
    ============================================================================ -/

inductive Expr where
  | eInt (n : Nat)
  | eBool (b : Bool)
  | eVar (x : Nat)
  | eBin (op : BinOp) (lhs rhs : Expr)
  | eBox (e : Expr)
  | eUnbox (e : Expr)
  | eEmit (e : Expr)
  | eLet (x : Nat) (rhs body : Expr)
  | eIf (cond thn els : Expr)
  deriving DecidableEq, Repr

inductive ParseErr where
  | unexpectedEOF
  | unexpectedTok (t : Tok)
  | trailingToks (rest : List Tok)
  | outOfFuel
  deriving DecidableEq, Repr

def binOpTok : BinOp → Tok
  | .add => .tkPlus
  | .sub => .tkMinus
  | .mul => .tkStar

def emitToks : Expr → List Tok
  | .eInt n => [.tkInt n]
  | .eBool b => [.tkBool b]
  | .eVar x => [.tkVar x]
  | .eBin op l r => [.tkLParen] ++ emitToks l ++ [binOpTok op] ++ emitToks r ++ [.tkRParen]
  | .eBox e => [.tkLParen, .tkBox] ++ emitToks e ++ [.tkRParen]
  | .eUnbox e => [.tkLParen, .tkUnbox] ++ emitToks e ++ [.tkRParen]
  | .eEmit e => [.tkLParen, .tkEmit] ++ emitToks e ++ [.tkRParen]
  | .eLet x rhs body =>
    [.tkLParen, .tkLet, .tkVar x, .tkEq] ++ emitToks rhs ++ [.tkIn] ++ emitToks body ++ [.tkRParen]
  | .eIf c t e =>
    [.tkLParen, .tkIf] ++ emitToks c ++ [.tkThen] ++ emitToks t ++ [.tkElse] ++ emitToks e ++ [.tkRParen]

def parseExpr : Nat → List Tok → Except ParseErr (Expr × List Tok)
  | 0, _ => .error .outOfFuel
  | _ + 1, [] => .error .unexpectedEOF
  | _ + 1, .tkInt n :: rest => .ok (.eInt n, rest)
  | _ + 1, .tkBool b :: rest => .ok (.eBool b, rest)
  | _ + 1, .tkVar x :: rest => .ok (.eVar x, rest)
  | fuel + 1, .tkLParen :: .tkBox :: rest => do
    let (e, r1) ← parseExpr fuel rest
    match r1 with
    | .tkRParen :: r2 => .ok (.eBox e, r2)
    | t :: _ => .error (.unexpectedTok t)
    | [] => .error .unexpectedEOF
  | fuel + 1, .tkLParen :: .tkUnbox :: rest => do
    let (e, r1) ← parseExpr fuel rest
    match r1 with
    | .tkRParen :: r2 => .ok (.eUnbox e, r2)
    | t :: _ => .error (.unexpectedTok t)
    | [] => .error .unexpectedEOF
  | fuel + 1, .tkLParen :: .tkEmit :: rest => do
    let (e, r1) ← parseExpr fuel rest
    match r1 with
    | .tkRParen :: r2 => .ok (.eEmit e, r2)
    | t :: _ => .error (.unexpectedTok t)
    | [] => .error .unexpectedEOF
  | fuel + 1, .tkLParen :: .tkLet :: .tkVar x :: .tkEq :: rest => do
    let (rhs, r1) ← parseExpr fuel rest
    match r1 with
    | .tkIn :: r2 => do
      let (body, r3) ← parseExpr fuel r2
      match r3 with
      | .tkRParen :: r4 => .ok (.eLet x rhs body, r4)
      | t :: _ => .error (.unexpectedTok t)
      | [] => .error .unexpectedEOF
    | t :: _ => .error (.unexpectedTok t)
    | [] => .error .unexpectedEOF
  | fuel + 1, .tkLParen :: .tkIf :: rest => do
    let (c, r1) ← parseExpr fuel rest
    match r1 with
    | .tkThen :: r2 => do
      let (t, r3) ← parseExpr fuel r2
      match r3 with
      | .tkElse :: r4 => do
        let (e, r5) ← parseExpr fuel r4
        match r5 with
        | .tkRParen :: r6 => .ok (.eIf c t e, r6)
        | tok :: _ => .error (.unexpectedTok tok)
        | [] => .error .unexpectedEOF
      | tok :: _ => .error (.unexpectedTok tok)
      | [] => .error .unexpectedEOF
    | tok :: _ => .error (.unexpectedTok tok)
    | [] => .error .unexpectedEOF
  | fuel + 1, .tkLParen :: rest => do
    let (l, r1) ← parseExpr fuel rest
    match r1 with
    | .tkPlus :: r2 => do
      let (r, r3) ← parseExpr fuel r2
      match r3 with
      | .tkRParen :: r4 => .ok (.eBin .add l r, r4)
      | t :: _ => .error (.unexpectedTok t)
      | [] => .error .unexpectedEOF
    | .tkMinus :: r2 => do
      let (r, r3) ← parseExpr fuel r2
      match r3 with
      | .tkRParen :: r4 => .ok (.eBin .sub l r, r4)
      | t :: _ => .error (.unexpectedTok t)
      | [] => .error .unexpectedEOF
    | .tkStar :: r2 => do
      let (r, r3) ← parseExpr fuel r2
      match r3 with
      | .tkRParen :: r4 => .ok (.eBin .mul l r, r4)
      | t :: _ => .error (.unexpectedTok t)
      | [] => .error .unexpectedEOF
    | t :: _ => .error (.unexpectedTok t)
    | [] => .error .unexpectedEOF
  | _ + 1, t :: _ => .error (.unexpectedTok t)

def parse (ts : List Tok) : Except ParseErr Expr := do
  let (e, rest) ← parseExpr (ts.length + 1) ts
  match rest with
  | [] => .ok e
  | _ => .error (.trailingToks rest)

def exprDepth : Expr → Nat
  | .eInt _ | .eBool _ | .eVar _ => 1
  | .eBin _ l r => max (exprDepth l) (exprDepth r) + 1
  | .eBox e | .eUnbox e | .eEmit e => exprDepth e + 1
  | .eLet _ r b => max (exprDepth r) (exprDepth b) + 1
  | .eIf c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e)) + 1

private theorem exprDepth_le_emitToks_length (e : Expr) :
    exprDepth e ≤ (emitToks e).length := by
  induction e with
  | eInt _ | eBool _ | eVar _ => simp [exprDepth, emitToks]
  | eBin op l r ihl ihr =>
    simp [exprDepth, emitToks]; omega
  | eBox e ih | eUnbox e ih | eEmit e ih =>
    simp [exprDepth, emitToks]; omega
  | eLet x r b ihr ihb =>
    simp [exprDepth, emitToks]; omega
  | eIf c t e ihc iht ihe =>
    simp [exprDepth, emitToks]; omega

private theorem emitToks_head_valid (e : Expr) :
    ∃ t rest, emitToks e = t :: rest ∧
      (t = .tkLParen ∨ (∃ n, t = .tkInt n) ∨ (∃ b, t = .tkBool b) ∨ (∃ x, t = .tkVar x)) := by
  cases e with
  | eInt n => exact ⟨.tkInt n, [], rfl, Or.inr (Or.inl ⟨n, rfl⟩)⟩
  | eBool b => exact ⟨.tkBool b, [], rfl, Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))⟩
  | eVar x => exact ⟨.tkVar x, [], rfl, Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))⟩
  | eBin op l r => exact ⟨.tkLParen, _, rfl, Or.inl rfl⟩
  | eBox e => exact ⟨.tkLParen, _, rfl, Or.inl rfl⟩
  | eUnbox e => exact ⟨.tkLParen, _, rfl, Or.inl rfl⟩
  | eEmit e => exact ⟨.tkLParen, _, rfl, Or.inl rfl⟩
  | eLet x r b => exact ⟨.tkLParen, _, rfl, Or.inl rfl⟩
  | eIf c t e => exact ⟨.tkLParen, _, rfl, Or.inl rfl⟩

private theorem parseExpr_emitToks (e : Expr) (rest : List Tok) (fuel : Nat)
    (hf : exprDepth e ≤ fuel) :
    parseExpr fuel (emitToks e ++ rest) = .ok (e, rest) := by
  induction e generalizing rest fuel with
  | eInt n =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f => rfl
  | eBool b =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f => rfl
  | eVar x =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f => rfl
  | eBox e ih =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f =>
      have hf' : exprDepth e ≤ f := by simp [exprDepth] at hf; omega
      simp only [emitToks, List.append_assoc, List.cons_append, List.nil_append, parseExpr]
      rw [ih (.tkRParen :: rest) f hf']
      rfl
  | eUnbox e ih =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f =>
      have hf' : exprDepth e ≤ f := by simp [exprDepth] at hf; omega
      simp only [emitToks, List.append_assoc, List.cons_append, List.nil_append, parseExpr]
      rw [ih (.tkRParen :: rest) f hf']
      rfl
  | eEmit e ih =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f =>
      have hf' : exprDepth e ≤ f := by simp [exprDepth] at hf; omega
      simp only [emitToks, List.append_assoc, List.cons_append, List.nil_append, parseExpr]
      rw [ih (.tkRParen :: rest) f hf']
      rfl
  | eLet x r b ihr ihb =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f =>
      have hfr : exprDepth r ≤ f := by simp [exprDepth] at hf; omega
      have hfb : exprDepth b ≤ f := by simp [exprDepth] at hf; omega
      simp only [emitToks, List.append_assoc, List.cons_append, List.nil_append, parseExpr]
      rw [ihr (.tkIn :: (emitToks b ++ (.tkRParen :: rest))) f hfr]
      simp only [bind, Except.bind]
      rw [ihb (.tkRParen :: rest) f hfb]
  | eIf c t e ihc iht ihe =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f =>
      have hfc : exprDepth c ≤ f := by simp [exprDepth] at hf; omega
      have hft : exprDepth t ≤ f := by simp [exprDepth] at hf; omega
      have hfe : exprDepth e ≤ f := by simp [exprDepth] at hf; omega
      simp only [emitToks, List.append_assoc, List.cons_append, List.nil_append, parseExpr]
      rw [ihc (.tkThen :: (emitToks t ++ (.tkElse :: (emitToks e ++ (.tkRParen :: rest))))) f hfc]
      simp only [bind, Except.bind]
      rw [iht (.tkElse :: (emitToks e ++ (.tkRParen :: rest))) f hft]
      dsimp only
      rw [ihe (.tkRParen :: rest) f hfe]
  | eBin op l r ihl ihr =>
    cases fuel with
    | zero => simp [exprDepth] at hf
    | succ f =>
      have hfl : exprDepth l ≤ f := by simp [exprDepth] at hf; omega
      have hfr : exprDepth r ≤ f := by simp [exprDepth] at hf; omega
      have ⟨t0, rest0, ht0, hvalid⟩ := emitToks_head_valid l
      have hstep :
          parseExpr (f + 1)
            (.tkLParen :: (emitToks l ++ (binOpTok op :: (emitToks r ++ (.tkRParen :: rest))))) =
          (do
            let (l', r1) ← parseExpr f (emitToks l ++ (binOpTok op :: (emitToks r ++ (.tkRParen :: rest))))
            match r1 with
            | .tkPlus :: r2 => do
              let (r', r3) ← parseExpr f r2
              match r3 with
              | .tkRParen :: r4 => .ok (.eBin .add l' r', r4)
              | t :: _ => .error (.unexpectedTok t)
              | [] => .error .unexpectedEOF
            | .tkMinus :: r2 => do
              let (r', r3) ← parseExpr f r2
              match r3 with
              | .tkRParen :: r4 => .ok (.eBin .sub l' r', r4)
              | t :: _ => .error (.unexpectedTok t)
              | [] => .error .unexpectedEOF
            | .tkStar :: r2 => do
              let (r', r3) ← parseExpr f r2
              match r3 with
              | .tkRParen :: r4 => .ok (.eBin .mul l' r', r4)
              | t :: _ => .error (.unexpectedTok t)
              | [] => .error .unexpectedEOF
            | t :: _ => .error (.unexpectedTok t)
            | [] => .error .unexpectedEOF) := by
        rw [ht0]
        rcases hvalid with rfl | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ <;> rfl
      simp only [emitToks, List.append_assoc, List.cons_append, List.nil_append]
      rw [hstep, ihl (binOpTok op :: (emitToks r ++ (.tkRParen :: rest))) f hfl]
      cases op
      · simp only [binOpTok, bind, Except.bind]; rw [ihr (.tkRParen :: rest) f hfr]
      · simp only [binOpTok, bind, Except.bind]; rw [ihr (.tkRParen :: rest) f hfr]
      · simp only [binOpTok, bind, Except.bind]; rw [ihr (.tkRParen :: rest) f hfr]

/-- **Stage 2 (Parse) Soundness**: Parsing the emitted token stream of any AST
    recovers the exact AST with zero trailing tokens. -/
theorem parse_emitToks_roundtrip (e : Expr) :
    parse (emitToks e) = .ok e := by
  unfold parse
  have hle := exprDepth_le_emitToks_length e
  have h := parseExpr_emitToks e [] ((emitToks e).length + 1) (by omega)
  simp only [List.append_nil] at h
  rw [h]
  rfl

/-- **Stages 1 + 2 Composed Round-Trip**: Rendering any AST to source characters,
    lexing, and parsing recovers the exact AST. -/
theorem lex_parse_roundtrip (e : Expr) :
    ∃ ts, lex (renderToks (emitToks e)) = .ok ts ∧ parse ts = .ok e :=
  ⟨emitToks e, lex_renderToks_roundtrip (emitToks e), parse_emitToks_roundtrip e⟩

/-! ============================================================================
    Part 4: Stage 3 — Type Checker (`Check`) & Source Operational Semantics
    ============================================================================ -/

abbrev TyEnv := List (Nat × Ty)
abbrev SrcEnv := List (Nat × Val)
abbrev SrcHeap := List Int

def lookupEnv {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | (y, v) :: rest, x => if x == y then some v else lookupEnv rest x

def typeCheck (Γ : TyEnv) : Expr → Option Ty
  | .eInt _ => some .tInt
  | .eBool _ => some .tBool
  | .eVar x => lookupEnv Γ x
  | .eBin _ l r =>
    match typeCheck Γ l, typeCheck Γ r with
    | some .tInt, some .tInt => some .tInt
    | _, _ => none
  | .eBox e =>
    match typeCheck Γ e with
    | some .tInt => some .tBox
    | _ => none
  | .eUnbox e =>
    match typeCheck Γ e with
    | some .tBox => some .tInt
    | _ => none
  | .eEmit e =>
    match typeCheck Γ e with
    | some .tInt => some .tInt
    | _ => none
  | .eLet x rhs body =>
    match typeCheck Γ rhs with
    | some τ1 => typeCheck ((x, τ1) :: Γ) body
    | none => none
  | .eIf c t e =>
    match typeCheck Γ c, typeCheck Γ t, typeCheck Γ e with
    | some .tBool, some τ1, some τ2 => if τ1 == τ2 then some τ1 else none
    | _, _, _ => none

def evalSrc (ρ : SrcEnv) (h : SrcHeap) : Expr → Option (Val × SrcHeap × List ObsEvent)
  | .eInt n => some (.vInt (Int.ofNat n), h, [])
  | .eBool b => some (.vBool b, h, [])
  | .eVar x =>
    match lookupEnv ρ x with
    | some v => some (v, h, [])
    | none => none
  | .eBin op l r =>
    match evalSrc ρ h l with
    | some (.vInt a, h1, tr1) =>
      match evalSrc ρ h1 r with
      | some (.vInt b, h2, tr2) => some (.vInt (evalBinOp op a b), h2, tr1 ++ tr2)
      | _ => none
    | _ => none
  | .eBox e =>
    match evalSrc ρ h e with
    | some (.vInt k, h1, tr1) =>
      let addr := h1.length
      some (.vBox addr, h1 ++ [k], tr1)
    | _ => none
  | .eUnbox e =>
    match evalSrc ρ h e with
    | some (.vBox addr, h1, tr1) =>
      match h1[addr]? with
      | some k => some (.vInt k, h1, tr1)
      | none => none
    | _ => none
  | .eEmit e =>
    match evalSrc ρ h e with
    | some (.vInt k, h1, tr1) => some (.vInt k, h1, tr1 ++ [.emit k])
    | _ => none
  | .eLet x rhs body =>
    match evalSrc ρ h rhs with
    | some (v1, h1, tr1) =>
      match evalSrc ((x, v1) :: ρ) h1 body with
      | some (v2, h2, tr2) => some (v2, h2, tr1 ++ tr2)
      | none => none
    | none => none
  | .eIf c t e =>
    match evalSrc ρ h c with
    | some (.vBool true, h1, tr1) =>
      match evalSrc ρ h1 t with
      | some (v, h2, tr2) => some (v, h2, tr1 ++ tr2)
      | none => none
    | some (.vBool false, h1, tr1) =>
      match evalSrc ρ h1 e with
      | some (v, h2, tr2) => some (v, h2, tr1 ++ tr2)
      | none => none
    | _ => none

def ValHasTy (h : SrcHeap) : Val → Ty → Prop
  | .vInt _, .tInt => True
  | .vBool _, .tBool => True
  | .vBox a, .tBox => a < h.length
  | _, _ => False

def EnvMatchesTy (Γ : TyEnv) (ρ : SrcEnv) (h : SrcHeap) : Prop :=
  ∀ x τ, lookupEnv Γ x = some τ → ∃ v, lookupEnv ρ x = some v ∧ ValHasTy h v τ

private theorem valHasTy_mono {h1 h2 : SrcHeap} {v : Val} {τ : Ty}
    (hv : ValHasTy h1 v τ) (hle : h1.length ≤ h2.length) : ValHasTy h2 v τ := by
  cases v <;> cases τ <;> simp only [ValHasTy] at hv ⊢
  all_goals first | trivial | exact Nat.lt_of_lt_of_le hv hle

private theorem envMatchesTy_mono {Γ : TyEnv} {ρ : SrcEnv} {h1 h2 : SrcHeap}
    (henv : EnvMatchesTy Γ ρ h1) (hle : h1.length ≤ h2.length) : EnvMatchesTy Γ ρ h2 := by
  intro x τ hx
  obtain ⟨v, hv, hty⟩ := henv x τ hx
  exact ⟨v, hv, valHasTy_mono hty hle⟩

private theorem envMatchesTy_cons {Γ : TyEnv} {ρ : SrcEnv} {h : SrcHeap}
    (x : Nat) {v : Val} {τ : Ty}
    (henv : EnvMatchesTy Γ ρ h) (hv : ValHasTy h v τ) :
    EnvMatchesTy ((x, τ) :: Γ) ((x, v) :: ρ) h := by
  intro y τ' hy
  simp only [lookupEnv] at hy ⊢
  by_cases heq : (y == x) = true
  · simp [heq] at hy ⊢
    subst hy
    exact hv
  · simp [heq] at hy ⊢
    exact henv y τ' hy

/-- **Stage 3 (Check) Soundness (Progress + Type Preservation + Heap Monotonicity)**:
    Every well-typed Zed expression evaluates to a well-typed value without
    getting stuck, preserving heap address validity. -/
theorem check_sound_progress_preservation (e : Expr) (Γ : TyEnv) (ρ : SrcEnv)
    (h : SrcHeap) (τ : Ty)
    (hty : typeCheck Γ e = some τ)
    (henv : EnvMatchesTy Γ ρ h) :
    ∃ v h' tr, evalSrc ρ h e = some (v, h', tr) ∧
      ValHasTy h' v τ ∧ h.length ≤ h'.length := by
  induction e generalizing Γ ρ h τ with
  | eInt n =>
    simp only [typeCheck] at hty
    injection hty with hτ; subst hτ
    exact ⟨.vInt (Int.ofNat n), h, [], rfl, trivial, Nat.le_refl _⟩
  | eBool b =>
    simp only [typeCheck] at hty
    injection hty with hτ; subst hτ
    exact ⟨.vBool b, h, [], rfl, trivial, Nat.le_refl _⟩
  | eVar x =>
    simp only [typeCheck] at hty
    obtain ⟨v, hv, hvty⟩ := henv x τ hty
    exact ⟨v, h, [], by simp [evalSrc, hv], hvty, Nat.le_refl _⟩
  | eBin op l r ihl ihr =>
    simp only [typeCheck] at hty
    cases hl : typeCheck Γ l with
    | none => simp [hl] at hty
    | some τl =>
      cases τl with
      | tBool | tBox => simp [hl] at hty
      | tInt =>
        cases hr : typeCheck Γ r with
        | none => simp [hl, hr] at hty
        | some τr =>
          cases τr with
          | tBool | tBox => simp [hl, hr] at hty
          | tInt =>
            simp [hl, hr] at hty; subst hty
            obtain ⟨vl, h1, tr1, hevl, hvtl, hle1⟩ := ihl Γ ρ h .tInt hl henv
            cases vl with
            | vBool _ | vBox _ => simp [ValHasTy] at hvtl
            | vInt a =>
              have henv1 := envMatchesTy_mono henv hle1
              obtain ⟨vr, h2, tr2, hevr, hvtr, hle2⟩ := ihr Γ ρ h1 .tInt hr henv1
              cases vr with
              | vBool _ | vBox _ => simp [ValHasTy] at hvtr
              | vInt b =>
                refine ⟨.vInt (evalBinOp op a b), h2, tr1 ++ tr2, ?_, trivial, Nat.le_trans hle1 hle2⟩
                simp [evalSrc, hevl, hevr]
  | eBox e ih =>
    simp only [typeCheck] at hty
    cases he : typeCheck Γ e with
    | none => simp [he] at hty
    | some τe =>
      cases τe with
      | tBool | tBox => simp [he] at hty
      | tInt =>
        simp [he] at hty; subst hty
        obtain ⟨ve, h1, tr1, heve, hvte, hle1⟩ := ih Γ ρ h .tInt he henv
        cases ve with
        | vBool _ | vBox _ => simp [ValHasTy] at hvte
        | vInt k =>
          refine ⟨.vBox h1.length, h1 ++ [k], tr1, ?_, ?_, ?_⟩
          · simp [evalSrc, heve]
          · simp [ValHasTy]
          · simp; omega
  | eUnbox e ih =>
    simp only [typeCheck] at hty
    cases he : typeCheck Γ e with
    | none => simp [he] at hty
    | some τe =>
      cases τe with
      | tInt | tBool => simp [he] at hty
      | tBox =>
        simp [he] at hty; subst hty
        obtain ⟨ve, h1, tr1, heve, hvte, hle1⟩ := ih Γ ρ h .tBox he henv
        cases ve with
        | vInt _ | vBool _ => simp [ValHasTy] at hvte
        | vBox a =>
          have ha : a < h1.length := hvte
          have hget : ∃ k, h1[a]? = some k := ⟨h1[a], List.getElem?_eq_getElem ha⟩
          obtain ⟨k, hk⟩ := hget
          refine ⟨.vInt k, h1, tr1, ?_, trivial, hle1⟩
          simp [evalSrc, heve, hk]
  | eEmit e ih =>
    simp only [typeCheck] at hty
    cases he : typeCheck Γ e with
    | none => simp [he] at hty
    | some τe =>
      cases τe with
      | tBool | tBox => simp [he] at hty
      | tInt =>
        simp [he] at hty; subst hty
        obtain ⟨ve, h1, tr1, heve, hvte, hle1⟩ := ih Γ ρ h .tInt he henv
        cases ve with
        | vBool _ | vBox _ => simp [ValHasTy] at hvte
        | vInt k =>
          refine ⟨.vInt k, h1, tr1 ++ [.emit k], ?_, trivial, hle1⟩
          simp [evalSrc, heve]
  | eLet x rhs body ihr ihb =>
    simp only [typeCheck] at hty
    cases hr : typeCheck Γ rhs with
    | none => simp [hr] at hty
    | some τ1 =>
      simp [hr] at hty
      obtain ⟨v1, h1, tr1, hevr, hvt1, hle1⟩ := ihr Γ ρ h τ1 hr henv
      have henv1 := envMatchesTy_cons x (envMatchesTy_mono henv hle1) hvt1
      obtain ⟨v2, h2, tr2, hevb, hvt2, hle2⟩ := ihb ((x, τ1) :: Γ) ((x, v1) :: ρ) h1 τ hty henv1
      refine ⟨v2, h2, tr1 ++ tr2, ?_, hvt2, Nat.le_trans hle1 hle2⟩
      simp [evalSrc, hevr, hevb]
  | eIf c t e ihc iht ihe =>
    simp only [typeCheck] at hty
    cases hc : typeCheck Γ c with
    | none => simp [hc] at hty
    | some τc =>
      cases τc with
      | tInt | tBox => simp [hc] at hty
      | tBool =>
        cases ht : typeCheck Γ t with
        | none => simp [hc, ht] at hty
        | some τ1 =>
          cases he : typeCheck Γ e with
          | none => simp [hc, ht, he] at hty
          | some τ2 =>
            simp only [hc, ht, he] at hty
            by_cases heq : τ1 = τ2
            · subst heq
              simp at hty; subst hty
              obtain ⟨vc, h1, tr1, hevc, hvtc, hle1⟩ := ihc Γ ρ h .tBool hc henv
              cases vc with
              | vInt _ | vBox _ => simp [ValHasTy] at hvtc
              | vBool b =>
                have henv1 := envMatchesTy_mono henv hle1
                cases b with
                | true =>
                  obtain ⟨vt, h2, tr2, hevt, hvtt, hle2⟩ := iht Γ ρ h1 τ1 ht henv1
                  refine ⟨vt, h2, tr1 ++ tr2, ?_, hvtt, Nat.le_trans hle1 hle2⟩
                  simp [evalSrc, hevc, hevt]
                | false =>
                  obtain ⟨ve, h2, tr2, heve, hvte, hle2⟩ := ihe Γ ρ h1 τ1 he henv1
                  refine ⟨ve, h2, tr1 ++ tr2, ?_, hvte, Nat.le_trans hle1 hle2⟩
                  simp [evalSrc, hevc, heve]
            · have hbeq : (τ1 == τ2) = false := beq_false_of_ne heq
              simp [hbeq] at hty

/-! ============================================================================
    Part 5: Stage 4 — Perceus Owned-by-Default RC Elaboration (`Perceus`)
    ============================================================================ -/

inductive PExpr where
  | pInt (n : Int)
  | pBool (b : Bool)
  | pVar (x : Nat) (isBox : Bool)   -- when isBox = true, emits explicit Perceus rc_dup
  | pBin (op : BinOp) (lhs rhs : PExpr)
  | pBox (e : PExpr)
  | pUnbox (e : PExpr)              -- reads payload and emits explicit Perceus rc_drop
  | pEmit (e : PExpr)
  | pLet (x : Nat) (isBox : Bool) (rhs body : PExpr) -- emits rc_drop on x at scope exit when isBox
  | pIf (cond thn els : PExpr)
  deriving DecidableEq, Repr

/-- Perceus heap: each slot stores `(payload, refCount)`. `rc = 0` means freed. -/
abbrev PerceusHeap := List (Int × Nat)

def totalRC : PerceusHeap → Nat
  | [] => 0
  | (_, rc) :: rest => rc + totalRC rest

def slotRC (ph : PerceusHeap) (a : Nat) : Nat :=
  match ph[a]? with
  | some (_, rc) => rc
  | none => 0

def slotPayload (ph : PerceusHeap) (a : Nat) : Option Int :=
  match ph[a]? with
  | some (k, _) => some k
  | none => none

def rcAlloc (ph : PerceusHeap) (k : Int) : Nat × PerceusHeap :=
  (ph.length, ph ++ [(k, 1)])

def rcDup (ph : PerceusHeap) (a : Nat) : Option PerceusHeap :=
  match ph[a]? with
  | some (k, rc) =>
    if rc > 0 then some (ph.set a (k, rc + 1)) else none
  | none => none

def rcDrop (ph : PerceusHeap) (a : Nat) : Option PerceusHeap :=
  match ph[a]? with
  | some (k, rc) =>
    if rc > 0 then some (ph.set a (k, rc - 1)) else none
  | none => none

def rcUnbox (ph : PerceusHeap) (a : Nat) : Option (Int × PerceusHeap) :=
  match ph[a]? with
  | some (k, rc) =>
    if rc > 0 then some (k, ph.set a (k, rc - 1)) else none
  | none => none

def elabPerceus (Γ : TyEnv) : Expr → PExpr
  | .eInt n => .pInt (Int.ofNat n)
  | .eBool b => .pBool b
  | .eVar x =>
    let isBox := match lookupEnv Γ x with | some .tBox => true | _ => false
    .pVar x isBox
  | .eBin op l r => .pBin op (elabPerceus Γ l) (elabPerceus Γ r)
  | .eBox e => .pBox (elabPerceus Γ e)
  | .eUnbox e => .pUnbox (elabPerceus Γ e)
  | .eEmit e => .pEmit (elabPerceus Γ e)
  | .eLet x rhs body =>
    let τ1 := typeCheck Γ rhs
    let isBox := τ1 == some .tBox
    let Γ' := match τ1 with | some t => (x, t) :: Γ | none => Γ
    .pLet x isBox (elabPerceus Γ rhs) (elabPerceus Γ' body)
  | .eIf c t e => .pIf (elabPerceus Γ c) (elabPerceus Γ t) (elabPerceus Γ e)

def evalPerceus (ρ : SrcEnv) (ph : PerceusHeap) :
    PExpr → Option (Val × PerceusHeap × List ObsEvent)
  | .pInt n => some (.vInt n, ph, [])
  | .pBool b => some (.vBool b, ph, [])
  | .pVar x isBox =>
    match lookupEnv ρ x with
    | some v =>
      if isBox then
        match v with
        | .vBox a =>
          match rcDup ph a with
          | some ph' => some (.vBox a, ph', [])
          | none => none
        | _ => none
      else
        some (v, ph, [])
    | none => none
  | .pBin op l r =>
    match evalPerceus ρ ph l with
    | some (.vInt a, ph1, tr1) =>
      match evalPerceus ρ ph1 r with
      | some (.vInt b, ph2, tr2) => some (.vInt (evalBinOp op a b), ph2, tr1 ++ tr2)
      | _ => none
    | _ => none
  | .pBox e =>
    match evalPerceus ρ ph e with
    | some (.vInt k, ph1, tr1) =>
      let (addr, ph2) := rcAlloc ph1 k
      some (.vBox addr, ph2, tr1)
    | _ => none
  | .pUnbox e =>
    match evalPerceus ρ ph e with
    | some (.vBox a, ph1, tr1) =>
      match rcUnbox ph1 a with
      | some (k, ph2) => some (.vInt k, ph2, tr1)
      | none => none
    | _ => none
  | .pEmit e =>
    match evalPerceus ρ ph e with
    | some (.vInt k, ph1, tr1) => some (.vInt k, ph1, tr1 ++ [.emit k])
    | _ => none
  | .pLet x isBox rhs body =>
    match evalPerceus ρ ph rhs with
    | some (v1, ph1, tr1) =>
      match evalPerceus ((x, v1) :: ρ) ph1 body with
      | some (v2, ph2, tr2) =>
        if isBox then
          match v1 with
          | .vBox a =>
            match rcDrop ph2 a with
            | some ph3 => some (v2, ph3, tr1 ++ tr2)
            | none => none
          | _ => none
        else
          some (v2, ph2, tr1 ++ tr2)
      | none => none
    | none => none
  | .pIf c t e =>
    match evalPerceus ρ ph c with
    | some (.vBool true, ph1, tr1) =>
      match evalPerceus ρ ph1 t with
      | some (v, ph2, tr2) => some (v, ph2, tr1 ++ tr2)
      | none => none
    | some (.vBool false, ph1, tr1) =>
      match evalPerceus ρ ph1 e with
      | some (v, ph2, tr2) => some (v, ph2, tr1 ++ tr2)
      | none => none
    | _ => none

/-! Perceus Exact Reference-Count Conservation Invariant -/

def valBoxCount (v : Val) (a : Nat) : Nat :=
  match v with
  | .vBox b => if b == a then 1 else 0
  | _ => 0

def envBoxCount : SrcEnv → Nat → Nat
  | [], _ => 0
  | (_, v) :: rest, a => valBoxCount v a + envBoxCount rest a

/-- `PerceusMatch sh ph ρ extra` states that:
    1. Source heap `sh` and Perceus heap `ph` have identical length and payloads.
    2. Every heap slot's RC equals the exact number of live references in `ρ` plus `extra`. -/
structure PerceusMatch (sh : SrcHeap) (ph : PerceusHeap) (ρ : SrcEnv) (extra : Nat → Nat) : Prop where
  len_eq : ph.length = sh.length
  payload_eq : ∀ a, slotPayload ph a = sh[a]?
  rc_eq : ∀ a, slotRC ph a = envBoxCount ρ a + extra a

private theorem envBoxCount_pos_of_lookup {ρ : SrcEnv} {x a : Nat}
    (hl : lookupEnv ρ x = some (.vBox a)) : 0 < envBoxCount ρ a := by
  induction ρ with
  | nil => simp [lookupEnv] at hl
  | cons kv rest ih =>
    cases kv with
    | mk y v =>
      simp only [lookupEnv] at hl
      split at hl
      · injection hl with hv; subst hv
        simp only [envBoxCount, valBoxCount, beq_self_eq_true, ite_true]
        omega
      · have h := ih hl
        simp only [envBoxCount]
        omega

private theorem envBoxCount_out_of_bounds {ρ : SrcEnv} {sh : SrcHeap}
    (henv_exact : ∀ kv ∈ ρ, match kv.2 with | .vBox a => a < sh.length | _ => True)
    {a : Nat} (ha : sh.length ≤ a) : envBoxCount ρ a = 0 := by
  induction ρ with
  | nil => rfl
  | cons kv rest ih =>
    have h1 := henv_exact kv (List.mem_cons_self ..)
    have hrest := ih (fun z hz => henv_exact z (List.mem_cons_of_mem _ hz))
    cases kv with
    | mk y v =>
      cases v with
      | vInt _ | vBool _ => simp [envBoxCount, valBoxCount, hrest]
      | vBox b =>
        simp only [] at h1
        have hne : (b == a) = false := beq_false_of_ne (by omega)
        simp [envBoxCount, valBoxCount, hne, hrest]

def EnvHeapValid (ρ : SrcEnv) (n : Nat) : Prop :=
  ∀ kv ∈ ρ, match kv.2 with | .vBox a => a < n | _ => True

private theorem envHeapValid_mono {ρ : SrcEnv} {n m : Nat}
    (hv : EnvHeapValid ρ n) (hle : n ≤ m) : EnvHeapValid ρ m := by
  intro kv hmem
  have h := hv kv hmem
  cases hkv : kv.2 with
  | vInt _ | vBool _ => trivial
  | vBox a =>
    simp [hkv] at h
    exact Nat.lt_of_lt_of_le h hle

private theorem slotPayload_set (ph : PerceusHeap) (a : Nat) (k : Int) (rc : Nat)
    (ha : a < ph.length) (hpay : slotPayload ph a = some k) (b : Nat) :
    slotPayload (ph.set a (k, rc)) b = slotPayload ph b := by
  unfold slotPayload
  by_cases hba : b = a
  · subst hba
    rw [List.getElem?_set_self ha]
    unfold slotPayload at hpay
    cases hget : ph[b]? with
    | none => simp [hget] at hpay
    | some p =>
      cases p with
      | mk p1 p2 =>
        simp [hget] at hpay
        simp [hpay]
  · rw [List.getElem?_set_ne (Ne.symm hba)]

private theorem slotRC_set (ph : PerceusHeap) (a : Nat) (k : Int) (rc : Nat)
    (ha : a < ph.length) (b : Nat) :
    slotRC (ph.set a (k, rc)) b = if b = a then rc else slotRC ph b := by
  unfold slotRC
  by_cases hba : b = a
  · subst hba
    simp [List.getElem?_set_self ha]
  · simp [hba, List.getElem?_set_ne (Ne.symm hba)]

private theorem totalRC_eq_zero_of_all_slotRC_zero (ph : PerceusHeap)
    (hz : ∀ a, slotRC ph a = 0) : totalRC ph = 0 := by
  induction ph with
  | nil => rfl
  | cons slot rest ih =>
    cases slot with
    | mk k rc =>
      have h0 : rc = 0 := by
        have := hz 0
        simpa [slotRC] using this
      have hrest : ∀ a, slotRC rest a = 0 := by
        intro a
        have := hz (a + 1)
        simpa [slotRC] using this
      simp [totalRC, h0, ih hrest]

/-- **Stage 4 (Perceus) Simulation & Exact RC Conservation Theorem**:
    For every well-typed Zed expression `e`, executing `elabPerceus Γ e` succeeds
    with zero UAF/double-free faults, produces the exact same value and trace as
    `evalSrc`, and maintains exact per-address reference count conservation. -/
theorem perceus_sound_rc_conservation (e : Expr) (Γ : TyEnv) (ρ : SrcEnv)
    (sh : SrcHeap) (ph : PerceusHeap) (τ : Ty)
    (hty : typeCheck Γ e = some τ)
    (henv : EnvMatchesTy Γ ρ sh)
    (hvalid : EnvHeapValid ρ sh.length)
    (hmatch : PerceusMatch sh ph ρ (fun _ => 0)) :
    ∃ v sh' ph' tr,
      evalSrc ρ sh e = some (v, sh', tr) ∧
      evalPerceus ρ ph (elabPerceus Γ e) = some (v, ph', tr) ∧
      ValHasTy sh' v τ ∧
      sh.length ≤ sh'.length ∧
      PerceusMatch sh' ph' ρ (valBoxCount v) := by
  induction e generalizing Γ ρ sh ph τ with
  | eInt n =>
    simp only [typeCheck] at hty; injection hty with hτ; subst hτ
    refine ⟨.vInt (Int.ofNat n), sh, ph, [], rfl, rfl, trivial, Nat.le_refl _, ?_⟩
    exact ⟨hmatch.len_eq, hmatch.payload_eq, fun a => by simpa [valBoxCount] using hmatch.rc_eq a⟩
  | eBool b =>
    simp only [typeCheck] at hty; injection hty with hτ; subst hτ
    refine ⟨.vBool b, sh, ph, [], rfl, rfl, trivial, Nat.le_refl _, ?_⟩
    exact ⟨hmatch.len_eq, hmatch.payload_eq, fun a => by simpa [valBoxCount] using hmatch.rc_eq a⟩
  | eVar x =>
    simp only [typeCheck] at hty
    obtain ⟨v, hv, hvty⟩ := henv x τ hty
    cases τ with
    | tInt =>
      cases v with
      | vBool _ | vBox _ => simp [ValHasTy] at hvty
      | vInt k =>
        refine ⟨.vInt k, sh, ph, [], by simp [evalSrc, hv], ?_, trivial, Nat.le_refl _, ?_⟩
        · simp [elabPerceus, hty, evalPerceus, hv]
        · exact ⟨hmatch.len_eq, hmatch.payload_eq, fun a => by simpa [valBoxCount] using hmatch.rc_eq a⟩
    | tBool =>
      cases v with
      | vInt _ | vBox _ => simp [ValHasTy] at hvty
      | vBool b =>
        refine ⟨.vBool b, sh, ph, [], by simp [evalSrc, hv], ?_, trivial, Nat.le_refl _, ?_⟩
        · simp [elabPerceus, hty, evalPerceus, hv]
        · exact ⟨hmatch.len_eq, hmatch.payload_eq, fun a => by simpa [valBoxCount] using hmatch.rc_eq a⟩
    | tBox =>
      cases v with
      | vInt _ | vBool _ => simp [ValHasTy] at hvty
      | vBox a =>
        have ha_sh : a < sh.length := hvty
        have ha_ph : a < ph.length := by rw [hmatch.len_eq]; exact ha_sh
        have hpos : 0 < envBoxCount ρ a := envBoxCount_pos_of_lookup hv
        have hget : ∃ p, ph[a]? = some p := ⟨ph[a], List.getElem?_eq_getElem ha_ph⟩
        obtain ⟨⟨k, rc⟩, hslot⟩ := hget
        have hrc_eq : rc = envBoxCount ρ a := by
          have := hmatch.rc_eq a
          simp [slotRC, hslot] at this
          exact this
        have hrc_pos : rc > 0 := by omega
        have hdup : rcDup ph a = some (ph.set a (k, rc + 1)) := by
          simp [rcDup, hslot, hrc_pos]
        refine ⟨.vBox a, sh, ph.set a (k, rc + 1), [], by simp [evalSrc, hv], ?_, ha_sh, Nat.le_refl _, ?_⟩
        · simp [elabPerceus, hty, evalPerceus, hv, hdup]
        · refine ⟨by simp [hmatch.len_eq], ?_, ?_⟩
          · intro b
            rw [slotPayload_set ph a k (rc + 1) ha_ph (by simp [slotPayload, hslot])]
            exact hmatch.payload_eq b
          · intro b
            rw [slotRC_set ph a k (rc + 1) ha_ph b]
            by_cases hba : b = a
            · subst hba; simp [valBoxCount, hrc_eq]
            · have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
              simpa [hba, valBoxCount, hne] using hmatch.rc_eq b
  | eBin op l r ihl ihr =>
    simp only [typeCheck] at hty
    cases hl : typeCheck Γ l with
    | none => simp [hl] at hty
    | some τl =>
      cases τl with
      | tBool | tBox => simp [hl] at hty
      | tInt =>
        cases hr : typeCheck Γ r with
        | none => simp [hl, hr] at hty
        | some τr =>
          cases τr with
          | tBool | tBox => simp [hl, hr] at hty
          | tInt =>
            simp [hl, hr] at hty; subst hty
            obtain ⟨vl, sh1, ph1, tr1, hesl, hepl, hvtl, hle1, hm1⟩ :=
              ihl Γ ρ sh ph .tInt hl henv hvalid hmatch
            cases vl with
            | vBool _ | vBox _ => simp [ValHasTy] at hvtl
            | vInt a =>
              have hm1' : PerceusMatch sh1 ph1 ρ (fun _ => 0) :=
                ⟨hm1.len_eq, hm1.payload_eq, fun x => by simpa [valBoxCount] using hm1.rc_eq x⟩
              obtain ⟨vr, sh2, ph2, tr2, hesr, hepr, hvtr, hle2, hm2⟩ :=
                ihr Γ ρ sh1 ph1 .tInt hr (envMatchesTy_mono henv hle1) (envHeapValid_mono hvalid hle1) hm1'
              cases vr with
              | vBool _ | vBox _ => simp [ValHasTy] at hvtr
              | vInt b =>
                refine ⟨.vInt (evalBinOp op a b), sh2, ph2, tr1 ++ tr2, ?_, ?_, trivial, Nat.le_trans hle1 hle2, ?_⟩
                · simp [evalSrc, hesl, hesr]
                · simp [elabPerceus, evalPerceus, hepl, hepr]
                · exact ⟨hm2.len_eq, hm2.payload_eq, fun x => by simpa [valBoxCount] using hm2.rc_eq x⟩
  | eBox e ih =>
    simp only [typeCheck] at hty
    cases he : typeCheck Γ e with
    | none => simp [he] at hty
    | some τe =>
      cases τe with
      | tBool | tBox => simp [he] at hty
      | tInt =>
        simp [he] at hty; subst hty
        obtain ⟨ve, sh1, ph1, tr1, hese, hepe, hvte, hle1, hm1⟩ :=
          ih Γ ρ sh ph .tInt he henv hvalid hmatch
        cases ve with
        | vBool _ | vBox _ => simp [ValHasTy] at hvte
        | vInt k =>
          have hvalid1 : EnvHeapValid ρ sh1.length := envHeapValid_mono hvalid hle1
          refine ⟨.vBox sh1.length, sh1 ++ [k], ph1 ++ [(k, 1)], tr1, ?_, ?_, ?_, ?_, ?_⟩
          · simp [evalSrc, hese]
          · simp [elabPerceus, evalPerceus, hepe, rcAlloc, hm1.len_eq]
          · simp [ValHasTy]
          · simp; omega
          · refine ⟨by simp [hm1.len_eq], ?_, ?_⟩
            · intro a
              unfold slotPayload
              by_cases hlt : a < ph1.length
              · have hlt' : a < sh1.length := by rw [← hm1.len_eq]; exact hlt
                rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt']
                exact hm1.payload_eq a
              · by_cases heq : a = ph1.length
                · subst heq
                  rw [List.getElem?_append_right (Nat.le_refl _)]
                  rw [hm1.len_eq, List.getElem?_append_right (Nat.le_refl _)]
                  simp
                · have h1 : (ph1 ++ [(k, 1)])[a]? = none :=
                    List.getElem?_eq_none (by simp; omega)
                  have h2 : (sh1 ++ [k])[a]? = none :=
                    List.getElem?_eq_none (by simp; rw [← hm1.len_eq]; omega)
                  rw [h1, h2]
            · intro a
              unfold slotRC
              by_cases hlt : a < ph1.length
              · have hne : (sh1.length == a) = false := beq_false_of_ne (by rw [← hm1.len_eq]; omega)
                rw [List.getElem?_append_left hlt]
                have := hm1.rc_eq a
                simpa [slotRC, valBoxCount, hne] using this
              · by_cases heq : a = ph1.length
                · subst heq
                  rw [List.getElem?_append_right (Nat.le_refl _)]
                  have hzero : envBoxCount ρ sh1.length = 0 :=
                    envBoxCount_out_of_bounds hvalid1 (Nat.le_refl _)
                  simp [valBoxCount, hm1.len_eq, hzero]
                · have hne : (sh1.length == a) = false := beq_false_of_ne (by rw [← hm1.len_eq]; omega)
                  have h1 : (ph1 ++ [(k, 1)])[a]? = none :=
                    List.getElem?_eq_none (by simp; omega)
                  have hzero : envBoxCount ρ a = 0 :=
                    envBoxCount_out_of_bounds hvalid1 (by rw [← hm1.len_eq]; omega)
                  simp [h1, valBoxCount, hne, hzero]
  | eUnbox e ih =>
    simp only [typeCheck] at hty
    cases he : typeCheck Γ e with
    | none => simp [he] at hty
    | some τe =>
      cases τe with
      | tInt | tBool => simp [he] at hty
      | tBox =>
        simp [he] at hty; subst hty
        obtain ⟨ve, sh1, ph1, tr1, hese, hepe, hvte, hle1, hm1⟩ :=
          ih Γ ρ sh ph .tBox he henv hvalid hmatch
        cases ve with
        | vInt _ | vBool _ => simp [ValHasTy] at hvte
        | vBox a =>
          have ha_sh : a < sh1.length := hvte
          have ha_ph : a < ph1.length := by rw [hm1.len_eq]; exact ha_sh
          have hget : ∃ p, ph1[a]? = some p := ⟨ph1[a], List.getElem?_eq_getElem ha_ph⟩
          obtain ⟨⟨k, rc⟩, hslot⟩ := hget
          have hsh_get : sh1[a]? = some k := by
            have := hm1.payload_eq a
            simp [slotPayload, hslot] at this
            exact this.symm
          have hrc_eq : rc = envBoxCount ρ a + 1 := by
            have := hm1.rc_eq a
            simp [slotRC, hslot, valBoxCount] at this
            exact this
          have hrc_pos : rc > 0 := by omega
          have hunbox : rcUnbox ph1 a = some (k, ph1.set a (k, rc - 1)) := by
            simp [rcUnbox, hslot, hrc_pos]
          refine ⟨.vInt k, sh1, ph1.set a (k, rc - 1), tr1, ?_, ?_, trivial, hle1, ?_⟩
          · simp [evalSrc, hese, hsh_get]
          · simp [elabPerceus, evalPerceus, hepe, hunbox]
          · refine ⟨by simp [hm1.len_eq], ?_, ?_⟩
            · intro b
              rw [slotPayload_set ph1 a k (rc - 1) ha_ph (by simp [slotPayload, hslot])]
              exact hm1.payload_eq b
            · intro b
              rw [slotRC_set ph1 a k (rc - 1) ha_ph b]
              by_cases hba : b = a
              · subst hba; simp [valBoxCount]; omega
              · have hne : (a == b) = false := beq_false_of_ne (Ne.symm hba)
                have := hm1.rc_eq b
                simpa [hba, valBoxCount, hne] using this
  | eEmit e ih =>
    simp only [typeCheck] at hty
    cases he : typeCheck Γ e with
    | none => simp [he] at hty
    | some τe =>
      cases τe with
      | tBool | tBox => simp [he] at hty
      | tInt =>
        simp [he] at hty; subst hty
        obtain ⟨ve, sh1, ph1, tr1, hese, hepe, hvte, hle1, hm1⟩ :=
          ih Γ ρ sh ph .tInt he henv hvalid hmatch
        cases ve with
        | vBool _ | vBox _ => simp [ValHasTy] at hvte
        | vInt k =>
          refine ⟨.vInt k, sh1, ph1, tr1 ++ [.emit k], ?_, ?_, trivial, hle1, ?_⟩
          · simp [evalSrc, hese]
          · simp [elabPerceus, evalPerceus, hepe]
          · exact ⟨hm1.len_eq, hm1.payload_eq, fun a => by simpa [valBoxCount] using hm1.rc_eq a⟩
  | eLet x rhs body ihr ihb =>
    simp only [typeCheck] at hty
    cases hr : typeCheck Γ rhs with
    | none => simp [hr] at hty
    | some τ1 =>
      simp [hr] at hty
      obtain ⟨v1, sh1, ph1, tr1, hesr, hepr, hvt1, hle1, hm1⟩ :=
        ihr Γ ρ sh ph τ1 hr henv hvalid hmatch
      have henv1 := envMatchesTy_cons x (envMatchesTy_mono henv hle1) hvt1
      have hvalid1 : EnvHeapValid ((x, v1) :: ρ) sh1.length := by
        intro kv hmem
        cases hmem with
        | head =>
          cases v1 <;> cases τ1 <;> simp [ValHasTy] at hvt1 ⊢
          exact hvt1
        | tail _ hm => exact envHeapValid_mono hvalid hle1 kv hm
      have hm1_ext : PerceusMatch sh1 ph1 ((x, v1) :: ρ) (fun _ => 0) :=
        ⟨hm1.len_eq, hm1.payload_eq, fun a => by
          have := hm1.rc_eq a
          simp only [envBoxCount, Nat.add_zero]
          omega⟩
      obtain ⟨v2, sh2, ph2, tr2, hesb, hepb, hvt2, hle2, hm2⟩ :=
        ihb ((x, τ1) :: Γ) ((x, v1) :: ρ) sh1 ph1 τ hty henv1 hvalid1 hm1_ext
      cases τ1 with
      | tInt | tBool =>
        have hvb1 : ∀ a, valBoxCount v1 a = 0 := by
          cases v1 with
          | vInt _ | vBool _ => intro a; rfl
          | vBox _ => simp [ValHasTy] at hvt1
        refine ⟨v2, sh2, ph2, tr1 ++ tr2, ?_, ?_, hvt2, Nat.le_trans hle1 hle2, ?_⟩
        · simp [evalSrc, hesr, hesb]
        · simp [elabPerceus, hr, evalPerceus, hepr, hepb]
        · refine ⟨hm2.len_eq, hm2.payload_eq, fun a => ?_⟩
          have := hm2.rc_eq a
          simp only [envBoxCount, hvb1 a, Nat.zero_add] at this
          exact this
      | tBox =>
        cases v1 with
        | vInt _ | vBool _ => simp [ValHasTy] at hvt1
        | vBox a1 =>
          have ha1_sh2 : a1 < sh2.length := Nat.lt_of_lt_of_le hvt1 hle2
          have ha1_ph2 : a1 < ph2.length := by rw [hm2.len_eq]; exact ha1_sh2
          have hget : ∃ p, ph2[a1]? = some p := ⟨ph2[a1], List.getElem?_eq_getElem ha1_ph2⟩
          obtain ⟨⟨k, rc⟩, hslot⟩ := hget
          have hrc_eq : rc = 1 + envBoxCount ρ a1 + valBoxCount v2 a1 := by
            have := hm2.rc_eq a1
            have hself : valBoxCount (.vBox a1) a1 = 1 := by simp [valBoxCount]
            simp only [slotRC, hslot, envBoxCount, hself] at this
            omega
          have hrc_pos : rc > 0 := by omega
          have hdrop : rcDrop ph2 a1 = some (ph2.set a1 (k, rc - 1)) := by
            simp [rcDrop, hslot, hrc_pos]
          refine ⟨v2, sh2, ph2.set a1 (k, rc - 1), tr1 ++ tr2, ?_, ?_, hvt2, Nat.le_trans hle1 hle2, ?_⟩
          · simp [evalSrc, hesr, hesb]
          · simp [elabPerceus, hr, evalPerceus, hepr, hepb, hdrop]
          · refine ⟨by simp [hm2.len_eq], ?_, ?_⟩
            · intro b
              rw [slotPayload_set ph2 a1 k (rc - 1) ha1_ph2 (by simp [slotPayload, hslot])]
              exact hm2.payload_eq b
            · intro b
              rw [slotRC_set ph2 a1 k (rc - 1) ha1_ph2 b]
              by_cases hba : b = a1
              · subst hba; simp; omega
              · have hne : (a1 == b) = false := beq_false_of_ne (Ne.symm hba)
                have := hm2.rc_eq b
                simp [hba, envBoxCount, valBoxCount, hne] at this ⊢
                exact this
  | eIf c t e ihc iht ihe =>
    simp only [typeCheck] at hty
    cases hc : typeCheck Γ c with
    | none => simp [hc] at hty
    | some τc =>
      cases τc with
      | tInt | tBox => simp [hc] at hty
      | tBool =>
        cases ht : typeCheck Γ t with
        | none => simp [hc, ht] at hty
        | some τ1 =>
          cases he : typeCheck Γ e with
          | none => simp [hc, ht, he] at hty
          | some τ2 =>
            simp only [hc, ht, he] at hty
            by_cases heq : τ1 = τ2
            · subst heq
              simp at hty; subst hty
              obtain ⟨vc, sh1, ph1, tr1, hesc, hepc, hvtc, hle1, hm1⟩ :=
                ihc Γ ρ sh ph .tBool hc henv hvalid hmatch
              cases vc with
              | vInt _ | vBox _ => simp [ValHasTy] at hvtc
              | vBool b =>
                have hm1' : PerceusMatch sh1 ph1 ρ (fun _ => 0) :=
                  ⟨hm1.len_eq, hm1.payload_eq, fun a => by simpa [valBoxCount] using hm1.rc_eq a⟩
                cases b with
                | true =>
                  obtain ⟨vt, sh2, ph2, tr2, hest, hept, hvtt, hle2, hm2⟩ :=
                    iht Γ ρ sh1 ph1 τ1 ht (envMatchesTy_mono henv hle1) (envHeapValid_mono hvalid hle1) hm1'
                  refine ⟨vt, sh2, ph2, tr1 ++ tr2, ?_, ?_, hvtt, Nat.le_trans hle1 hle2, hm2⟩
                  · simp [evalSrc, hesc, hest]
                  · simp [elabPerceus, evalPerceus, hepc, hept]
                | false =>
                  obtain ⟨ve, sh2, ph2, tr2, hese, hepe, hvte, hle2, hm2⟩ :=
                    ihe Γ ρ sh1 ph1 τ1 he (envMatchesTy_mono henv hle1) (envHeapValid_mono hvalid hle1) hm1'
                  refine ⟨ve, sh2, ph2, tr1 ++ tr2, ?_, ?_, hvte, Nat.le_trans hle1 hle2, hm2⟩
                  · simp [evalSrc, hesc, hese]
                  · simp [elabPerceus, evalPerceus, hepc, hepe]
            · have hbeq : (τ1 == τ2) = false := beq_false_of_ne heq
              simp [hbeq] at hty

/-- **Stage 4 Corollary — Zero Memory Leaks for Closed `Int`-Typed Programs**: -/
theorem perceus_closed_int_zero_leak (e : Expr) (hty : typeCheck [] e = some .tInt) :
    ∃ k sh' ph' tr,
      evalSrc [] [] e = some (.vInt k, sh', tr) ∧
      evalPerceus [] [] (elabPerceus [] e) = some (.vInt k, ph', tr) ∧
      totalRC ph' = 0 := by
  have henv : EnvMatchesTy [] [] [] := fun _ _ h => nomatch h
  have hval : EnvHeapValid [] 0 := fun _ h => nomatch h
  have hmatch : PerceusMatch [] [] [] (fun _ => 0) :=
    ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨v, sh', ph', tr, hes, hep, hvty, _, hm⟩ :=
    perceus_sound_rc_conservation e [] [] [] [] .tInt hty henv hval hmatch
  cases v with
  | vBool _ | vBox _ => simp [ValHasTy] at hvty
  | vInt k =>
    refine ⟨k, sh', ph', tr, hes, hep, ?_⟩
    apply totalRC_eq_zero_of_all_slotRC_zero
    intro a
    have := hm.rc_eq a
    simpa [envBoxCount, valBoxCount] using this

/-! ============================================================================
    Part 6: Stage 5 — Purity-Guarded IR Optimizer (`Opt`)
    ============================================================================ -/

/-- `isPureInt p` holds when `p` is guaranteed to evaluate to an `Int` without
    emitting any observable events or mutating/allocating the Perceus heap. -/
def isPureInt : PExpr → Bool
  | .pInt _ => true
  | .pBin _ l r => isPureInt l && isPureInt r
  | _ => false

def optBin (op : BinOp) (l r : PExpr) : PExpr :=
  match op, l, r with
  | op, .pInt a, .pInt b => .pInt (evalBinOp op a b)
  | .add, x, .pInt 0 => x
  | .add, .pInt 0, x => x
  | .sub, x, .pInt 0 => x
  | .mul, x, .pInt 1 => x
  | .mul, .pInt 1, x => x
  | .mul, x, .pInt 0 => if isPureInt x then .pInt 0 else .pBin .mul x (.pInt 0)
  | .mul, .pInt 0, x => if isPureInt x then .pInt 0 else .pBin .mul (.pInt 0) x
  | op, x, y => .pBin op x y

def optPExpr : PExpr → PExpr
  | .pInt n => .pInt n
  | .pBool b => .pBool b
  | .pVar x isBox => .pVar x isBox
  | .pBin op l r => optBin op (optPExpr l) (optPExpr r)
  | .pBox e => .pBox (optPExpr e)
  | .pUnbox e => .pUnbox (optPExpr e)
  | .pEmit e => .pEmit (optPExpr e)
  | .pLet x isBox rhs body => .pLet x isBox (optPExpr rhs) (optPExpr body)
  | .pIf c t e =>
    match optPExpr c with
    | .pBool true => optPExpr t
    | .pBool false => optPExpr e
    | c' => .pIf c' (optPExpr t) (optPExpr e)

private theorem isPureInt_eval (p : PExpr) (hp : isPureInt p = true)
    (ρ : SrcEnv) (ph : PerceusHeap) :
    ∃ k, evalPerceus ρ ph p = some (.vInt k, ph, []) := by
  induction p with
  | pInt n => exact ⟨n, rfl⟩
  | pBin op l r ihl ihr =>
    simp only [isPureInt, Bool.and_eq_true] at hp
    obtain ⟨kl, hkl⟩ := ihl hp.1
    obtain ⟨kr, hkr⟩ := ihr hp.2
    exact ⟨evalBinOp op kl kr, by simp [evalPerceus, hkl, hkr]⟩
  | pBool _ | pVar _ _ | pBox _ | pUnbox _ | pEmit _ | pLet _ _ _ _ | pIf _ _ _ =>
    simp [isPureInt] at hp

private theorem optBin_sound (op : BinOp) (l r : PExpr) (ρ : SrcEnv) (ph : PerceusHeap)
    (v : Val) (ph' : PerceusHeap) (tr : List ObsEvent)
    (heval : evalPerceus ρ ph (.pBin op l r) = some (v, ph', tr)) :
    evalPerceus ρ ph (optBin op l r) = some (v, ph', tr) := by
  simp only [evalPerceus] at heval
  cases hl : evalPerceus ρ ph l with
  | none => simp [hl] at heval
  | some resl =>
    rcases resl with ⟨vl, ph1, tr1⟩
    cases vl with
    | vBool _ | vBox _ => simp [hl] at heval
    | vInt a =>
      cases hr : evalPerceus ρ ph1 r with
      | none => simp [hl, hr] at heval
      | some resr =>
        rcases resr with ⟨vr, ph2, tr2⟩
        cases vr with
        | vBool _ | vBox _ => simp [hl, hr] at heval
        | vInt b =>
          simp only [hl, hr, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          unfold optBin
          split
          · -- op, pInt a', pInt b'
            simp [evalPerceus] at hl hr
            rcases hl with ⟨rfl, rfl, rfl⟩
            rcases hr with ⟨rfl, rfl, rfl⟩
            simp [evalPerceus]
          · -- add, l, pInt 0
            simp [evalPerceus] at hr
            rcases hr with ⟨rfl, rfl, rfl⟩
            simpa [evalBinOp] using hl
          · -- add, pInt 0, r
            simp [evalPerceus] at hl
            rcases hl with ⟨rfl, rfl, rfl⟩
            simpa [evalBinOp] using hr
          · -- sub, l, pInt 0
            simp [evalPerceus] at hr
            rcases hr with ⟨rfl, rfl, rfl⟩
            simpa [evalBinOp] using hl
          · -- mul, l, pInt 1
            simp [evalPerceus] at hr
            rcases hr with ⟨rfl, rfl, rfl⟩
            simpa [evalBinOp] using hl
          · -- mul, pInt 1, r
            simp [evalPerceus] at hl
            rcases hl with ⟨rfl, rfl, rfl⟩
            simpa [evalBinOp] using hr
          · -- mul, l, pInt 0
            simp [evalPerceus] at hr
            rcases hr with ⟨rfl, rfl, rfl⟩
            split
            · rename_i hpure
              obtain ⟨k, hk⟩ := isPureInt_eval l hpure ρ ph
              rw [hk] at hl
              injection hl with h1
              rcases Prod.mk.inj h1 with ⟨_, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              simp [evalPerceus, evalBinOp]
            · simp [evalPerceus, hl]
          · -- mul, pInt 0, r
            simp [evalPerceus] at hl
            rcases hl with ⟨rfl, rfl, rfl⟩
            split
            · rename_i hpure
              obtain ⟨k, hk⟩ := isPureInt_eval r hpure ρ ph
              rw [hk] at hr
              injection hr with h1
              rcases Prod.mk.inj h1 with ⟨_, h2⟩
              rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              simp [evalPerceus, evalBinOp]
            · simp [evalPerceus, hr]
          · -- fallback
            simp [evalPerceus, hl, hr]

/-- **Stage 5 (Opt) Soundness Theorem**:
    Every non-stuck Perceus IR program evaluates to the exact same value,
    exact same Perceus heap (and RC counts), and exact same observable trace
    after `optPExpr`. -/
theorem optPExpr_sound (p : PExpr) (ρ : SrcEnv) (ph : PerceusHeap)
    (v : Val) (ph' : PerceusHeap) (tr : List ObsEvent)
    (heval : evalPerceus ρ ph p = some (v, ph', tr)) :
    evalPerceus ρ ph (optPExpr p) = some (v, ph', tr) := by
  induction p generalizing ρ ph v ph' tr with
  | pInt _ | pBool _ | pVar _ _ => exact heval
  | pBin op l r ihl ihr =>
    simp only [optPExpr]
    apply optBin_sound
    simp only [evalPerceus] at heval ⊢
    cases hl : evalPerceus ρ ph l with
    | none => simp [hl] at heval
    | some resl =>
      rcases resl with ⟨vl, ph1, tr1⟩
      cases vl with
      | vBool _ | vBox _ => simp [hl] at heval
      | vInt a =>
        cases hr : evalPerceus ρ ph1 r with
        | none => simp [hl, hr] at heval
        | some resr =>
          rcases resr with ⟨vr, ph2, tr2⟩
          cases vr with
          | vBool _ | vBox _ => simp [hl, hr] at heval
          | vInt b =>
            simp only [hl, hr] at heval
            rw [ihl ρ ph (.vInt a) ph1 tr1 hl]
            dsimp only
            rw [ihr ρ ph1 (.vInt b) ph2 tr2 hr]
            exact heval
  | pBox e ih =>
    simp only [optPExpr, evalPerceus] at heval ⊢
    cases he : evalPerceus ρ ph e with
    | none => simp [he] at heval
    | some res =>
      rcases res with ⟨ve, ph1, tr1⟩
      cases ve with
      | vBool _ | vBox _ => simp [he] at heval
      | vInt k =>
        rw [ih ρ ph (.vInt k) ph1 tr1 he]
        simpa [he] using heval
  | pUnbox e ih =>
    simp only [optPExpr, evalPerceus] at heval ⊢
    cases he : evalPerceus ρ ph e with
    | none => simp [he] at heval
    | some res =>
      rcases res with ⟨ve, ph1, tr1⟩
      cases ve with
      | vInt _ | vBool _ => simp [he] at heval
      | vBox a =>
        rw [ih ρ ph (.vBox a) ph1 tr1 he]
        simpa [he] using heval
  | pEmit e ih =>
    simp only [optPExpr, evalPerceus] at heval ⊢
    cases he : evalPerceus ρ ph e with
    | none => simp [he] at heval
    | some res =>
      rcases res with ⟨ve, ph1, tr1⟩
      cases ve with
      | vBool _ | vBox _ => simp [he] at heval
      | vInt k =>
        rw [ih ρ ph (.vInt k) ph1 tr1 he]
        simpa [he] using heval
  | pLet x isBox rhs body ihr ihb =>
    simp only [optPExpr, evalPerceus] at heval ⊢
    cases hr : evalPerceus ρ ph rhs with
    | none => simp [hr] at heval
    | some res1 =>
      rcases res1 with ⟨v1, ph1, tr1⟩
      cases hb : evalPerceus ((x, v1) :: ρ) ph1 body with
      | none => simp [hr, hb] at heval
      | some res2 =>
        rcases res2 with ⟨v2, ph2, tr2⟩
        rw [ihr ρ ph v1 ph1 tr1 hr]
        dsimp only
        rw [ihb ((x, v1) :: ρ) ph1 v2 ph2 tr2 hb]
        simpa [hr, hb] using heval
  | pIf c t e ihc iht ihe =>
    simp only [optPExpr]
    simp only [evalPerceus] at heval
    cases hc : evalPerceus ρ ph c with
    | none => simp [hc] at heval
    | some resc =>
      rcases resc with ⟨vc, ph1, tr1⟩
      cases vc with
      | vInt _ | vBox _ => simp [hc] at heval
      | vBool b =>
        have hc' := ihc ρ ph (.vBool b) ph1 tr1 hc
        cases b with
        | true =>
          cases ht : evalPerceus ρ ph1 t with
          | none => simp [hc, ht] at heval
          | some rest =>
            rcases rest with ⟨vt, ph2, tr2⟩
            simp only [hc, ht, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            have ht' := iht ρ ph1 vt ph2 tr2 ht
            split
            · rename_i hoptc
              rw [hoptc] at hc'
              simp [evalPerceus] at hc'
              rcases hc' with ⟨rfl, rfl⟩
              simpa using ht'
            · rename_i hoptc
              rw [hoptc] at hc'
              simp [evalPerceus] at hc'
            · rename_i c' _ _
              simp only [evalPerceus]
              rw [hc']
              dsimp only
              rw [ht']
        | false =>
          cases he : evalPerceus ρ ph1 e with
          | none => simp [hc, he] at heval
          | some rese =>
            rcases rese with ⟨ve, ph2, tr2⟩
            simp only [hc, he, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            have he' := ihe ρ ph1 ve ph2 tr2 he
            split
            · rename_i hoptc
              rw [hoptc] at hc'
              simp [evalPerceus] at hc'
            · rename_i hoptc
              rw [hoptc] at hc'
              simp [evalPerceus] at hc'
              rcases hc' with ⟨rfl, rfl⟩
              simpa using he'
            · rename_i c' _ _
              simp only [evalPerceus]
              rw [hc']
              dsimp only
              rw [he']

/-! ============================================================================
    Part 7: Stage 6 — Code Generator (`Codegen`) & Object Machine Simulation
    ============================================================================ -/

/-- Runtime symbol identifiers resolved during Stage 7 (`Link`). -/
inductive SymId where
  | symRtAllocBox
  | symRtDupBox
  | symRtDropBox
  | symRtUnbox
  | symRtEmit
  deriving DecidableEq, Repr

/-- Relocatable object-code instructions emitted by Stage 6 (`Codegen`). -/
inductive ObjInstr where
  | oPushInt (n : Int)
  | oPushBool (b : Bool)
  | oLoadVar (x : Nat)
  | oBin (op : BinOp)
  | oPushBind (x : Nat)
  | oPopBindDiscard
  | oPopBindPush
  | oCallSym (sym : SymId)
  | oJmpFalse (rel : Nat)   -- skips `rel` instructions if top of stack is `false`
  | oJmp (rel : Nat)        -- unconditionally skips `rel` instructions
  deriving DecidableEq, Repr

structure RelocEntry where
  pc : Nat
  sym : SymId
  deriving DecidableEq, Repr

structure ObjectFile where
  code : List ObjInstr
  relocs : List RelocEntry
  deriving DecidableEq, Repr

def codegenInstrs : PExpr → List ObjInstr
  | .pInt n => [.oPushInt n]
  | .pBool b => [.oPushBool b]
  | .pVar x isBox =>
    if isBox then [.oLoadVar x, .oCallSym .symRtDupBox] else [.oLoadVar x]
  | .pBin op l r => codegenInstrs l ++ codegenInstrs r ++ [.oBin op]
  | .pBox e => codegenInstrs e ++ [.oCallSym .symRtAllocBox]
  | .pUnbox e => codegenInstrs e ++ [.oCallSym .symRtUnbox]
  | .pEmit e => codegenInstrs e ++ [.oCallSym .symRtEmit]
  | .pLet x isBox rhs body =>
    if isBox then
      codegenInstrs rhs ++ [.oPushBind x] ++ codegenInstrs body ++
        [.oPopBindPush, .oCallSym .symRtDropBox]
    else
      codegenInstrs rhs ++ [.oPushBind x] ++ codegenInstrs body ++ [.oPopBindDiscard]
  | .pIf c t e =>
    let ct := codegenInstrs c
    let tt := codegenInstrs t
    let et := codegenInstrs e
    ct ++ [.oJmpFalse (tt.length + 1)] ++ tt ++ [.oJmp et.length] ++ et

def collectRelocsAux (pc : Nat) : List ObjInstr → List RelocEntry
  | [] => []
  | .oCallSym s :: rest => ⟨pc, s⟩ :: collectRelocsAux (pc + 1) rest
  | _ :: rest => collectRelocsAux (pc + 1) rest

def codegenObj (p : PExpr) : ObjectFile :=
  let code := codegenInstrs p
  ⟨code, collectRelocsAux 0 code⟩

/-- Low-level machine state shared by Object and Linked Executable machines. -/
structure MachState where
  pc : Nat
  stack : List Val
  locals : SrcEnv
  heap : PerceusHeap
  trace : List ObsEvent
  deriving DecidableEq, Repr

def stepRtCall (sym : SymId) (st : MachState) : Option MachState :=
  match sym, st.stack with
  | .symRtAllocBox, .vInt k :: stk =>
    let (addr, ph') := rcAlloc st.heap k
    some { st with pc := st.pc + 1, stack := .vBox addr :: stk, heap := ph' }
  | .symRtDupBox, .vBox a :: stk =>
    match rcDup st.heap a with
    | some ph' => some { st with pc := st.pc + 1, stack := .vBox a :: stk, heap := ph' }
    | none => none
  | .symRtDropBox, .vBox a :: stk =>
    match rcDrop st.heap a with
    | some ph' => some { st with pc := st.pc + 1, stack := stk, heap := ph' }
    | none => none
  | .symRtUnbox, .vBox a :: stk =>
    match rcUnbox st.heap a with
    | some (k, ph') => some { st with pc := st.pc + 1, stack := .vInt k :: stk, heap := ph' }
    | none => none
  | .symRtEmit, .vInt k :: stk =>
    some { st with pc := st.pc + 1, stack := .vInt k :: stk, trace := st.trace ++ [.emit k] }
  | _, _ => none

def stepObjInstr (ins : ObjInstr) (st : MachState) : Option MachState :=
  match ins with
  | .oPushInt n => some { st with pc := st.pc + 1, stack := .vInt n :: st.stack }
  | .oPushBool b => some { st with pc := st.pc + 1, stack := .vBool b :: st.stack }
  | .oLoadVar x =>
    match lookupEnv st.locals x with
    | some v => some { st with pc := st.pc + 1, stack := v :: st.stack }
    | none => none
  | .oBin op =>
    match st.stack with
    | .vInt b :: .vInt a :: stk =>
      some { st with pc := st.pc + 1, stack := .vInt (evalBinOp op a b) :: stk }
    | _ => none
  | .oPushBind x =>
    match st.stack with
    | v :: stk => some { st with pc := st.pc + 1, stack := stk, locals := (x, v) :: st.locals }
    | [] => none
  | .oPopBindDiscard =>
    match st.locals with
    | _ :: rest => some { st with pc := st.pc + 1, locals := rest }
    | [] => none
  | .oPopBindPush =>
    match st.locals with
    | (_, v) :: rest => some { st with pc := st.pc + 1, stack := v :: st.stack, locals := rest }
    | [] => none
  | .oCallSym sym => stepRtCall sym st
  | .oJmpFalse rel =>
    match st.stack with
    | .vBool true :: stk => some { st with pc := st.pc + 1, stack := stk }
    | .vBool false :: stk => some { st with pc := st.pc + 1 + rel, stack := stk }
    | _ => none
  | .oJmp rel => some { st with pc := st.pc + 1 + rel }

/-- Multi-step object-code execution for `n` steps. -/
def runObjSteps (code : List ObjInstr) : Nat → MachState → Option MachState
  | 0, st => some st
  | n + 1, st =>
    match code[st.pc]? with
    | some ins =>
      match stepObjInstr ins st with
      | some st' => runObjSteps code n st'
      | none => none
    | none => none

private theorem runObjSteps_add (code : List ObjInstr) (n m : Nat) (st st1 st2 : MachState)
    (h1 : runObjSteps code n st = some st1)
    (h2 : runObjSteps code m st1 = some st2) :
    runObjSteps code (n + m) st = some st2 := by
  induction n generalizing st with
  | zero =>
    simp [runObjSteps] at h1
    subst h1
    simpa using h2
  | succ k ih =>
    simp only [Nat.succ_add, runObjSteps] at h1 ⊢
    cases hget : code[st.pc]? with
    | none => simp [hget] at h1
    | some ins =>
      simp only [hget] at h1 ⊢
      cases hstep : stepObjInstr ins st with
      | none => simp [hstep] at h1
      | some st' =>
        simp only [hstep] at h1 ⊢
        exact ih st' h1

private theorem getElem?_append_mid {α : Type} (a : List α) (x : α) (b : List α) (i : Nat)
    (hi : i = a.length) : (a ++ (x :: b))[i]? = some x := by
  subst hi
  rw [List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem getElem?_append_mid2 {α : Type} (a : List α) (x y : α) (b : List α) (i : Nat)
    (hi : i = a.length + 1) : (a ++ (x :: y :: b))[i]? = some y := by
  subst hi
  rw [List.getElem?_append_right (by omega)]
  have : a.length + 1 - a.length = 1 := by omega
  simp [this]

/-- Helper: codegen executes a sub-expression inside any surrounding prefix/suffix
    code block `(pre ++ codegenInstrs p ++ post)` starting at `pc = pre.length` and
    terminating at `pc = pre.length + (codegenInstrs p).length`. -/
theorem codegen_framed_sound (p : PExpr) (pre post : List ObjInstr)
    (stk : List Val) (ρ : SrcEnv) (ph : PerceusHeap) (tr0 : List ObsEvent)
    (v : Val) (ph' : PerceusHeap) (tr : List ObsEvent)
    (heval : evalPerceus ρ ph p = some (v, ph', tr)) :
    ∃ steps,
      runObjSteps (pre ++ codegenInstrs p ++ post) steps
        ⟨pre.length, stk, ρ, ph, tr0⟩ =
      some ⟨pre.length + (codegenInstrs p).length, v :: stk, ρ, ph', tr0 ++ tr⟩ := by
  induction p generalizing pre post stk ρ ph tr0 v ph' tr with
  | pInt n =>
    simp [evalPerceus] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    refine ⟨1, ?_⟩
    simp [codegenInstrs, runObjSteps, stepObjInstr]
  | pBool b =>
    simp [evalPerceus] at heval
    rcases heval with ⟨rfl, rfl, rfl⟩
    refine ⟨1, ?_⟩
    simp [codegenInstrs, runObjSteps, stepObjInstr]
  | pVar x isBox =>
    simp only [evalPerceus] at heval
    cases hl : lookupEnv ρ x with
    | none => simp [hl] at heval
    | some val =>
      cases isBox with
      | false =>
        simp [hl] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        refine ⟨1, ?_⟩
        simp [codegenInstrs, runObjSteps, stepObjInstr, hl]
      | true =>
        cases val with
        | vInt _ | vBool _ => simp [hl] at heval
        | vBox a =>
          cases hdup : rcDup ph a with
          | none => simp [hl, hdup] at heval
          | some ph1 =>
            simp [hl, hdup] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            refine ⟨2, ?_⟩
            simp [codegenInstrs, runObjSteps, stepObjInstr, stepRtCall, hl, hdup]
  | pBin op l r ihl ihr =>
    simp only [evalPerceus] at heval
    cases hl : evalPerceus ρ ph l with
    | none => simp [hl] at heval
    | some resl =>
      rcases resl with ⟨vl, ph1, tr1⟩
      cases vl with
      | vBool _ | vBox _ => simp [hl] at heval
      | vInt a =>
        cases hr : evalPerceus ρ ph1 r with
        | none => simp [hl, hr] at heval
        | some resr =>
          rcases resr with ⟨vr, ph2, tr2⟩
          cases vr with
          | vBool _ | vBox _ => simp [hl, hr] at heval
          | vInt b =>
            simp only [hl, hr, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            let code := pre ++ codegenInstrs (.pBin op l r) ++ post
            have hcode1 : code = pre ++ codegenInstrs l ++ (codegenInstrs r ++ [ObjInstr.oBin op] ++ post) := by
              simp [code, codegenInstrs, List.append_assoc]
            have hcode2 : code = (pre ++ codegenInstrs l) ++ codegenInstrs r ++ ([ObjInstr.oBin op] ++ post) := by
              simp [code, codegenInstrs, List.append_assoc]
            obtain ⟨sl, hsl⟩ := ihl pre (codegenInstrs r ++ [ObjInstr.oBin op] ++ post) stk ρ ph tr0 (.vInt a) ph1 tr1 hl
            obtain ⟨sr, hsr⟩ := ihr (pre ++ codegenInstrs l) ([ObjInstr.oBin op] ++ post) (.vInt a :: stk) ρ ph1 (tr0 ++ tr1) (.vInt b) ph2 tr2 hr
            rw [← hcode1] at hsl
            rw [← hcode2] at hsr
            simp only [List.length_append] at hsr
            have hbin : runObjSteps code 1
                ⟨pre.length + (codegenInstrs l).length + (codegenInstrs r).length,
                  .vInt b :: .vInt a :: stk, ρ, ph2, tr0 ++ tr1 ++ tr2⟩ =
                some ⟨pre.length + (codegenInstrs (.pBin op l r)).length,
                  .vInt (evalBinOp op a b) :: stk, ρ, ph2, tr0 ++ (tr1 ++ tr2)⟩ := by
              have hget : code[pre.length + (codegenInstrs l).length + (codegenInstrs r).length]? =
                  some (.oBin op) := by
                have hc : code = (pre ++ codegenInstrs l ++ codegenInstrs r) ++ (ObjInstr.oBin op :: post) := by
                  simp [code, codegenInstrs, List.append_assoc]
                rw [hc]
                exact getElem?_append_mid _ _ _ _ (by simp [List.length_append, Nat.add_assoc])
              simp only [runObjSteps, hget, stepObjInstr, codegenInstrs, List.length_append,
                List.length_singleton, List.append_assoc]
              congr 1; congr 1; omega
            refine ⟨sl + sr + 1, ?_⟩
            exact runObjSteps_add code (sl + sr) 1 _ _ _ (runObjSteps_add code sl sr _ _ _ hsl hsr) hbin
  | pBox e ih =>
    simp only [evalPerceus] at heval
    cases he : evalPerceus ρ ph e with
    | none => simp [he] at heval
    | some res =>
      rcases res with ⟨ve, ph1, tr1⟩
      cases ve with
      | vBool _ | vBox _ => simp [he] at heval
      | vInt k =>
        simp only [he, rcAlloc, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        let code := pre ++ codegenInstrs (.pBox e) ++ post
        have hcode1 : code = pre ++ codegenInstrs e ++ ([ObjInstr.oCallSym .symRtAllocBox] ++ post) := by
          simp [code, codegenInstrs, List.append_assoc]
        obtain ⟨se, hse⟩ := ih pre ([ObjInstr.oCallSym .symRtAllocBox] ++ post) stk ρ ph tr0 (.vInt k) ph1 tr1 he
        rw [← hcode1] at hse
        have halloc : runObjSteps code 1
            ⟨pre.length + (codegenInstrs e).length, .vInt k :: stk, ρ, ph1, tr0 ++ tr1⟩ =
            some ⟨pre.length + (codegenInstrs (.pBox e)).length,
              .vBox ph1.length :: stk, ρ, ph1 ++ [(k, 1)], tr0 ++ tr1⟩ := by
          have hget : code[pre.length + (codegenInstrs e).length]? = some (.oCallSym .symRtAllocBox) := by
            have hc : code = (pre ++ codegenInstrs e) ++ (ObjInstr.oCallSym .symRtAllocBox :: post) := by
              simp [code, codegenInstrs, List.append_assoc]
            rw [hc]
            exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
          simp only [runObjSteps, hget, stepObjInstr, stepRtCall, rcAlloc, codegenInstrs,
            List.length_append, List.length_singleton, Nat.add_assoc]
        exact ⟨se + 1, runObjSteps_add code se 1 _ _ _ hse halloc⟩
  | pUnbox e ih =>
    simp only [evalPerceus] at heval
    cases he : evalPerceus ρ ph e with
    | none => simp [he] at heval
    | some res =>
      rcases res with ⟨ve, ph1, tr1⟩
      cases ve with
      | vInt _ | vBool _ => simp [he] at heval
      | vBox a =>
        cases hu : rcUnbox ph1 a with
        | none => simp [he, hu] at heval
        | some p =>
          rcases p with ⟨k, ph2⟩
          simp only [he, hu, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          let code := pre ++ codegenInstrs (.pUnbox e) ++ post
          have hcode1 : code = pre ++ codegenInstrs e ++ ([ObjInstr.oCallSym .symRtUnbox] ++ post) := by
            simp [code, codegenInstrs, List.append_assoc]
          obtain ⟨se, hse⟩ := ih pre ([ObjInstr.oCallSym .symRtUnbox] ++ post) stk ρ ph tr0 (.vBox a) ph1 tr1 he
          rw [← hcode1] at hse
          have hunb : runObjSteps code 1
              ⟨pre.length + (codegenInstrs e).length, .vBox a :: stk, ρ, ph1, tr0 ++ tr1⟩ =
              some ⟨pre.length + (codegenInstrs (.pUnbox e)).length,
                .vInt k :: stk, ρ, ph2, tr0 ++ tr1⟩ := by
            have hget : code[pre.length + (codegenInstrs e).length]? = some (.oCallSym .symRtUnbox) := by
              have hc : code = (pre ++ codegenInstrs e) ++ (ObjInstr.oCallSym .symRtUnbox :: post) := by
                simp [code, codegenInstrs, List.append_assoc]
              rw [hc]
              exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
            simp only [runObjSteps, hget, stepObjInstr, stepRtCall, hu, codegenInstrs,
              List.length_append, List.length_singleton, Nat.add_assoc]
          exact ⟨se + 1, runObjSteps_add code se 1 _ _ _ hse hunb⟩
  | pEmit e ih =>
    simp only [evalPerceus] at heval
    cases he : evalPerceus ρ ph e with
    | none => simp [he] at heval
    | some res =>
      rcases res with ⟨ve, ph1, tr1⟩
      cases ve with
      | vBool _ | vBox _ => simp [he] at heval
      | vInt k =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl, rfl⟩
        let code := pre ++ codegenInstrs (.pEmit e) ++ post
        have hcode1 : code = pre ++ codegenInstrs e ++ ([ObjInstr.oCallSym .symRtEmit] ++ post) := by
          simp [code, codegenInstrs, List.append_assoc]
        obtain ⟨se, hse⟩ := ih pre ([ObjInstr.oCallSym .symRtEmit] ++ post) stk ρ ph tr0 (.vInt k) ph1 tr1 he
        rw [← hcode1] at hse
        have hemit : runObjSteps code 1
            ⟨pre.length + (codegenInstrs e).length, .vInt k :: stk, ρ, ph1, tr0 ++ tr1⟩ =
            some ⟨pre.length + (codegenInstrs (.pEmit e)).length,
              .vInt k :: stk, ρ, ph1, tr0 ++ (tr1 ++ [.emit k])⟩ := by
          have hget : code[pre.length + (codegenInstrs e).length]? = some (.oCallSym .symRtEmit) := by
            have hc : code = (pre ++ codegenInstrs e) ++ (ObjInstr.oCallSym .symRtEmit :: post) := by
              simp [code, codegenInstrs, List.append_assoc]
            rw [hc]
            exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
          simp only [runObjSteps, hget, stepObjInstr, stepRtCall, codegenInstrs,
            List.length_append, List.length_singleton, List.append_assoc, Nat.add_assoc]
        exact ⟨se + 1, runObjSteps_add code se 1 _ _ _ hse hemit⟩
  | pLet x isBox rhs body ihr ihb =>
    simp only [evalPerceus] at heval
    cases hr : evalPerceus ρ ph rhs with
    | none => simp [hr] at heval
    | some res1 =>
      rcases res1 with ⟨v1, ph1, tr1⟩
      cases hb : evalPerceus ((x, v1) :: ρ) ph1 body with
      | none => simp [hr, hb] at heval
      | some res2 =>
        rcases res2 with ⟨v2, ph2, tr2⟩
        cases isBox with
        | false =>
          simp only [hr, hb, Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, rfl⟩
          let preB : List ObjInstr := pre ++ codegenInstrs rhs ++ [ObjInstr.oPushBind x]
          let code := pre ++ codegenInstrs (.pLet x false rhs body) ++ post
          have hcode1 : code = pre ++ codegenInstrs rhs ++
              ([ObjInstr.oPushBind x] ++ codegenInstrs body ++ [ObjInstr.oPopBindDiscard] ++ post) := by
            simp [code, codegenInstrs, List.append_assoc]
          have hcode2 : code = preB ++ codegenInstrs body ++ ([ObjInstr.oPopBindDiscard] ++ post) := by
            simp [code, preB, codegenInstrs, List.append_assoc]
          obtain ⟨sr, hsr⟩ := ihr pre ([ObjInstr.oPushBind x] ++ codegenInstrs body ++ [ObjInstr.oPopBindDiscard] ++ post)
            stk ρ ph tr0 v1 ph1 tr1 hr
          obtain ⟨sb, hsb⟩ := ihb preB ([ObjInstr.oPopBindDiscard] ++ post)
            stk ((x, v1) :: ρ) ph1 (tr0 ++ tr1) v2 ph2 tr2 hb
          rw [← hcode1] at hsr
          rw [← hcode2] at hsb
          have hbind : runObjSteps code 1
              ⟨pre.length + (codegenInstrs rhs).length, v1 :: stk, ρ, ph1, tr0 ++ tr1⟩ =
              some ⟨preB.length, stk, (x, v1) :: ρ, ph1, tr0 ++ tr1⟩ := by
            have hget : code[pre.length + (codegenInstrs rhs).length]? = some (.oPushBind x) := by
              have hc : code = (pre ++ codegenInstrs rhs) ++
                  (ObjInstr.oPushBind x :: (codegenInstrs body ++ [ObjInstr.oPopBindDiscard] ++ post)) := by
                simp [code, codegenInstrs, List.append_assoc]
              rw [hc]
              exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
            simp only [runObjSteps, hget, stepObjInstr, preB, List.length_append, List.length_singleton]
          have hpop : runObjSteps code 1
              ⟨preB.length + (codegenInstrs body).length,
                v2 :: stk, (x, v1) :: ρ, ph2, tr0 ++ tr1 ++ tr2⟩ =
              some ⟨pre.length + (codegenInstrs (.pLet x false rhs body)).length,
                v2 :: stk, ρ, ph2, tr0 ++ (tr1 ++ tr2)⟩ := by
            have hget : code[preB.length + (codegenInstrs body).length]? = some .oPopBindDiscard := by
              have hc : code = (preB ++ codegenInstrs body) ++ (ObjInstr.oPopBindDiscard :: post) := by
                simp [code, preB, codegenInstrs, List.append_assoc]
              rw [hc]
              exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
            simp only [runObjSteps]
            rw [hget]
            simp only [stepObjInstr, preB, codegenInstrs,
              Bool.false_eq_true, ite_false, List.length_append, List.length_singleton,
              List.append_assoc]
            congr 1; congr 1; omega
          refine ⟨sr + 1 + sb + 1, ?_⟩
          exact runObjSteps_add code (sr + 1 + sb) 1 _ _ _
            (runObjSteps_add code (sr + 1) sb _ _ _
              (runObjSteps_add code sr 1 _ _ _ hsr hbind) hsb) hpop
        | true =>
          cases v1 with
          | vInt _ | vBool _ => simp [hr, hb] at heval
          | vBox a =>
            cases hdrop : rcDrop ph2 a with
            | none => simp [hr, hb, hdrop] at heval
            | some ph3 =>
              simp only [hr, hb, hdrop, ite_true, Option.some.injEq, Prod.mk.injEq] at heval
              rcases heval with ⟨rfl, rfl, rfl⟩
              let preB : List ObjInstr := pre ++ codegenInstrs rhs ++ [ObjInstr.oPushBind x]
              let code := pre ++ codegenInstrs (.pLet x true rhs body) ++ post
              have hcode1 : code = pre ++ codegenInstrs rhs ++
                  ([ObjInstr.oPushBind x] ++ codegenInstrs body ++ [ObjInstr.oPopBindPush, ObjInstr.oCallSym .symRtDropBox] ++ post) := by
                simp [code, codegenInstrs, List.append_assoc]
              have hcode2 : code = preB ++ codegenInstrs body ++
                  ([ObjInstr.oPopBindPush, ObjInstr.oCallSym .symRtDropBox] ++ post) := by
                simp [code, preB, codegenInstrs, List.append_assoc]
              obtain ⟨sr, hsr⟩ := ihr pre
                ([ObjInstr.oPushBind x] ++ codegenInstrs body ++ [ObjInstr.oPopBindPush, ObjInstr.oCallSym .symRtDropBox] ++ post)
                stk ρ ph tr0 (.vBox a) ph1 tr1 hr
              obtain ⟨sb, hsb⟩ := ihb preB
                ([ObjInstr.oPopBindPush, ObjInstr.oCallSym .symRtDropBox] ++ post)
                stk ((x, .vBox a) :: ρ) ph1 (tr0 ++ tr1) v2 ph2 tr2 hb
              rw [← hcode1] at hsr
              rw [← hcode2] at hsb
              have hbind : runObjSteps code 1
                  ⟨pre.length + (codegenInstrs rhs).length, .vBox a :: stk, ρ, ph1, tr0 ++ tr1⟩ =
                  some ⟨preB.length, stk, (x, .vBox a) :: ρ, ph1, tr0 ++ tr1⟩ := by
                have hget : code[pre.length + (codegenInstrs rhs).length]? = some (.oPushBind x) := by
                  have hc : code = (pre ++ codegenInstrs rhs) ++
                      (ObjInstr.oPushBind x :: (codegenInstrs body ++ [ObjInstr.oPopBindPush, ObjInstr.oCallSym .symRtDropBox] ++ post)) := by
                    simp [code, codegenInstrs, List.append_assoc]
                  rw [hc]
                  exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
                simp only [runObjSteps, hget, stepObjInstr, preB, List.length_append, List.length_singleton]
              have hpopdrop : runObjSteps code 2
                  ⟨preB.length + (codegenInstrs body).length,
                    v2 :: stk, (x, .vBox a) :: ρ, ph2, tr0 ++ tr1 ++ tr2⟩ =
                  some ⟨pre.length + (codegenInstrs (.pLet x true rhs body)).length,
                    v2 :: stk, ρ, ph3, tr0 ++ (tr1 ++ tr2)⟩ := by
                have hc : code = (preB ++ codegenInstrs body) ++
                    (ObjInstr.oPopBindPush :: ObjInstr.oCallSym .symRtDropBox :: post) := by
                  simp [code, preB, codegenInstrs, List.append_assoc]
                have hget0 : code[preB.length + (codegenInstrs body).length]? = some .oPopBindPush := by
                  rw [hc]
                  exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
                have hget1 : code[preB.length + (codegenInstrs body).length + 1]? =
                    some (.oCallSym .symRtDropBox) := by
                  rw [hc]
                  exact getElem?_append_mid2 _ _ _ _ _ (by simp [List.length_append])
                simp only [runObjSteps]
                rw [hget0]
                dsimp only [stepObjInstr]
                rw [hget1]
                dsimp only [stepObjInstr, stepRtCall]
                rw [hdrop]
                simp only [preB, codegenInstrs, ite_true, List.length_append, List.length_cons,
                  List.length_nil, List.append_assoc]
                congr 1; congr 1; omega
              refine ⟨sr + 1 + sb + 2, ?_⟩
              exact runObjSteps_add code (sr + 1 + sb) 2 _ _ _
                (runObjSteps_add code (sr + 1) sb _ _ _
                  (runObjSteps_add code sr 1 _ _ _ hsr hbind) hsb) hpopdrop
  | pIf c t e ihc iht ihe =>
    simp only [evalPerceus] at heval
    cases hc : evalPerceus ρ ph c with
    | none => simp [hc] at heval
    | some resc =>
      rcases resc with ⟨vc, ph1, tr1⟩
      cases vc with
      | vInt _ | vBox _ => simp [hc] at heval
      | vBool b =>
        let ct := codegenInstrs c
        let tt := codegenInstrs t
        let et := codegenInstrs e
        let code := pre ++ codegenInstrs (.pIf c t e) ++ post
        have hcode_c : code = pre ++ ct ++ ([ObjInstr.oJmpFalse (tt.length + 1)] ++ tt ++ [ObjInstr.oJmp et.length] ++ et ++ post) := by
          simp [code, ct, tt, et, codegenInstrs, List.append_assoc]
        obtain ⟨sc, hsc⟩ := ihc pre
          ([ObjInstr.oJmpFalse (tt.length + 1)] ++ tt ++ [ObjInstr.oJmp et.length] ++ et ++ post)
          stk ρ ph tr0 (.vBool b) ph1 tr1 hc
        rw [← hcode_c] at hsc
        cases b with
        | true =>
          cases ht : evalPerceus ρ ph1 t with
          | none => simp [hc, ht] at heval
          | some rest =>
            rcases rest with ⟨vt, ph2, tr2⟩
            simp only [hc, ht, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            let preT : List ObjInstr := pre ++ ct ++ [ObjInstr.oJmpFalse (tt.length + 1)]
            have hcode_t : code = preT ++ tt ++ ([ObjInstr.oJmp et.length] ++ et ++ post) := by
              simp [code, preT, ct, tt, et, codegenInstrs, List.append_assoc]
            obtain ⟨st_, hst_⟩ := iht preT ([ObjInstr.oJmp et.length] ++ et ++ post) stk ρ ph1 (tr0 ++ tr1) vt ph2 tr2 ht
            rw [← hcode_t] at hst_
            have hjmpf : runObjSteps code 1
                ⟨pre.length + ct.length, .vBool true :: stk, ρ, ph1, tr0 ++ tr1⟩ =
                some ⟨preT.length, stk, ρ, ph1, tr0 ++ tr1⟩ := by
              have hget : code[pre.length + ct.length]? = some (.oJmpFalse (tt.length + 1)) := by
                have hc' : code = (pre ++ ct) ++ (ObjInstr.oJmpFalse (tt.length + 1) :: (tt ++ [ObjInstr.oJmp et.length] ++ et ++ post)) := by
                  simp [code, ct, tt, et, codegenInstrs, List.append_assoc]
                rw [hc']
                exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
              simp only [runObjSteps, hget, stepObjInstr, preT, List.length_append, List.length_singleton]
            have hjmp : runObjSteps code 1
                ⟨preT.length + tt.length, vt :: stk, ρ, ph2, tr0 ++ tr1 ++ tr2⟩ =
                some ⟨pre.length + (codegenInstrs (.pIf c t e)).length,
                  vt :: stk, ρ, ph2, tr0 ++ (tr1 ++ tr2)⟩ := by
              have hget : code[preT.length + tt.length]? = some (.oJmp et.length) := by
                have hc' : code = (preT ++ tt) ++ (ObjInstr.oJmp et.length :: (et ++ post)) := by
                  simp [code, preT, ct, tt, et, codegenInstrs, List.append_assoc]
                rw [hc']
                exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
              simp only [runObjSteps]
              rw [hget]
              dsimp only [stepObjInstr]
              simp only [preT, codegenInstrs, ct, tt, et, List.length_append,
                List.length_singleton, List.append_assoc]
              congr 1; congr 1; omega
            refine ⟨sc + 1 + st_ + 1, ?_⟩
            exact runObjSteps_add code (sc + 1 + st_) 1 _ _ _
              (runObjSteps_add code (sc + 1) st_ _ _ _
                (runObjSteps_add code sc 1 _ _ _ hsc hjmpf) hst_) hjmp
        | false =>
          cases he : evalPerceus ρ ph1 e with
          | none => simp [hc, he] at heval
          | some rese =>
            rcases rese with ⟨ve, ph2, tr2⟩
            simp only [hc, he, Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl⟩
            let preE : List ObjInstr := pre ++ ct ++ [ObjInstr.oJmpFalse (tt.length + 1)] ++ tt ++ [ObjInstr.oJmp et.length]
            have hcode_e : code = preE ++ et ++ post := by
              simp [code, preE, ct, tt, et, codegenInstrs, List.append_assoc]
            obtain ⟨se, hse⟩ := ihe preE post stk ρ ph1 (tr0 ++ tr1) ve ph2 tr2 he
            rw [← hcode_e] at hse
            have hjmpf : runObjSteps code 1
                ⟨pre.length + ct.length, .vBool false :: stk, ρ, ph1, tr0 ++ tr1⟩ =
                some ⟨preE.length, stk, ρ, ph1, tr0 ++ tr1⟩ := by
              have hget : code[pre.length + ct.length]? = some (.oJmpFalse (tt.length + 1)) := by
                have hc' : code = (pre ++ ct) ++ (ObjInstr.oJmpFalse (tt.length + 1) :: (tt ++ [ObjInstr.oJmp et.length] ++ et ++ post)) := by
                  simp [code, ct, tt, et, codegenInstrs, List.append_assoc]
                rw [hc']
                exact getElem?_append_mid _ _ _ _ (by simp [List.length_append])
              simp only [runObjSteps, hget, stepObjInstr, preE, List.length_append,
                List.length_singleton, Nat.add_assoc]
            have hse' : runObjSteps code se
                ⟨preE.length, stk, ρ, ph1, tr0 ++ tr1⟩ =
                some ⟨pre.length + (codegenInstrs (.pIf c t e)).length,
                  ve :: stk, ρ, ph2, tr0 ++ (tr1 ++ tr2)⟩ := by
              rw [hse]
              simp only [preE, codegenInstrs, ct, tt, et, List.length_append,
                List.length_singleton, List.append_assoc]
              congr 1; congr 1; omega
            refine ⟨sc + 1 + se, ?_⟩
            exact runObjSteps_add code (sc + 1) se _ _ _
              (runObjSteps_add code sc 1 _ _ _ hsc hjmpf) hse'

/-- **Stage 6 (Codegen) Soundness Theorem**:
    Executing the object code generated for `p` from the initial machine state
    terminates at `pc = code.length` with `[v]` on the stack, empty locals,
    and exact Perceus heap `ph'` and trace `tr`. -/
theorem codegen_sound (p : PExpr) (v : Val) (ph' : PerceusHeap) (tr : List ObsEvent)
    (heval : evalPerceus [] [] p = some (v, ph', tr)) :
    ∃ steps,
      runObjSteps (codegenObj p).code steps ⟨0, [], [], [], []⟩ =
      some ⟨(codegenObj p).code.length, [v], [], ph', tr⟩ := by
  have h := codegen_framed_sound p [] [] [] [] [] [] v ph' tr heval
  simpa [codegenObj] using h

/-! ============================================================================
    Part 8: Stage 7 — Linker (`Link`) & Linked Executable Soundness
    ============================================================================ -/

/-- Linked executable instructions: all symbolic `.oCallSym` calls are patched
    to concrete runtime entry-point addresses `.xCallAddr`. -/
inductive ExecInstr where
  | xPushInt (n : Int)
  | xPushBool (b : Bool)
  | xLoadVar (x : Nat)
  | xBin (op : BinOp)
  | xPushBind (x : Nat)
  | xPopBindDiscard
  | xPopBindPush
  | xCallAddr (addr : Nat)
  | xJmpFalse (rel : Nat)
  | xJmp (rel : Nat)
  deriving DecidableEq, Repr

inductive LinkErr where
  | unresolvedSymbol (sym : SymId)
  deriving DecidableEq, Repr

structure Executable where
  code : List ExecInstr
  rtDispatch : Nat → Option SymId

def stdRtAddr : SymId → Option Nat
  | .symRtAllocBox => some 0x1000
  | .symRtDupBox   => some 0x1010
  | .symRtDropBox  => some 0x1020
  | .symRtUnbox    => some 0x1030
  | .symRtEmit     => some 0x1040

def stdRtDispatch (addr : Nat) : Option SymId :=
  match addr with
  | 0x1000 => some .symRtAllocBox
  | 0x1010 => some .symRtDupBox
  | 0x1020 => some .symRtDropBox
  | 0x1030 => some .symRtUnbox
  | 0x1040 => some .symRtEmit
  | _ => none

def linkInstr (rtAddr : SymId → Option Nat) : ObjInstr → Except LinkErr ExecInstr
  | .oPushInt n => .ok (.xPushInt n)
  | .oPushBool b => .ok (.xPushBool b)
  | .oLoadVar x => .ok (.xLoadVar x)
  | .oBin op => .ok (.xBin op)
  | .oPushBind x => .ok (.xPushBind x)
  | .oPopBindDiscard => .ok .xPopBindDiscard
  | .oPopBindPush => .ok .xPopBindPush
  | .oCallSym sym =>
    match rtAddr sym with
    | some addr => .ok (.xCallAddr addr)
    | none => .error (.unresolvedSymbol sym)
  | .oJmpFalse rel => .ok (.xJmpFalse rel)
  | .oJmp rel => .ok (.xJmp rel)

def linkCode (rtAddr : SymId → Option Nat) : List ObjInstr → Except LinkErr (List ExecInstr)
  | [] => .ok []
  | ins :: rest =>
    match linkInstr rtAddr ins with
    | .ok ins' =>
      match linkCode rtAddr rest with
      | .ok rest' => .ok (ins' :: rest')
      | .error e => .error e
    | .error e => .error e

def linkObject (rtAddr : SymId → Option Nat) (rtDispatch : Nat → Option SymId)
    (obj : ObjectFile) : Except LinkErr Executable :=
  match linkCode rtAddr obj.code with
  | .ok code' => .ok ⟨code', rtDispatch⟩
  | .error e => .error e

def stepExecInstr (rtDispatch : Nat → Option SymId) (ins : ExecInstr) (st : MachState) :
    Option MachState :=
  match ins with
  | .xPushInt n => some { st with pc := st.pc + 1, stack := .vInt n :: st.stack }
  | .xPushBool b => some { st with pc := st.pc + 1, stack := .vBool b :: st.stack }
  | .xLoadVar x =>
    match lookupEnv st.locals x with
    | some v => some { st with pc := st.pc + 1, stack := v :: st.stack }
    | none => none
  | .xBin op =>
    match st.stack with
    | .vInt b :: .vInt a :: stk =>
      some { st with pc := st.pc + 1, stack := .vInt (evalBinOp op a b) :: stk }
    | _ => none
  | .xPushBind x =>
    match st.stack with
    | v :: stk => some { st with pc := st.pc + 1, stack := stk, locals := (x, v) :: st.locals }
    | [] => none
  | .xPopBindDiscard =>
    match st.locals with
    | _ :: rest => some { st with pc := st.pc + 1, locals := rest }
    | [] => none
  | .xPopBindPush =>
    match st.locals with
    | (_, v) :: rest => some { st with pc := st.pc + 1, stack := v :: st.stack, locals := rest }
    | [] => none
  | .xCallAddr addr =>
    match rtDispatch addr with
    | some sym => stepRtCall sym st
    | none => none
  | .xJmpFalse rel =>
    match st.stack with
    | .vBool true :: stk => some { st with pc := st.pc + 1, stack := stk }
    | .vBool false :: stk => some { st with pc := st.pc + 1 + rel, stack := stk }
    | _ => none
  | .xJmp rel => some { st with pc := st.pc + 1 + rel }

def runExecSteps (exe : Executable) : Nat → MachState → Option MachState
  | 0, st => some st
  | n + 1, st =>
    match exe.code[st.pc]? with
    | some ins =>
      match stepExecInstr exe.rtDispatch ins st with
      | some st' => runExecSteps exe n st'
      | none => none
    | none => none

/-- A runtime symbol table pair `(rtAddr, rtDispatch)` is sound iff every
    `SymId` resolves to an address whose dispatch recovers that exact `SymId`. -/
def SoundRtTable (rtAddr : SymId → Option Nat) (rtDispatch : Nat → Option SymId) : Prop :=
  ∀ sym, ∃ addr, rtAddr sym = some addr ∧ rtDispatch addr = some sym

theorem stdRtTable_sound : SoundRtTable stdRtAddr stdRtDispatch := by
  intro sym
  cases sym with
  | symRtAllocBox => exact ⟨0x1000, rfl, rfl⟩
  | symRtDupBox   => exact ⟨0x1010, rfl, rfl⟩
  | symRtDropBox  => exact ⟨0x1020, rfl, rfl⟩
  | symRtUnbox    => exact ⟨0x1030, rfl, rfl⟩
  | symRtEmit     => exact ⟨0x1040, rfl, rfl⟩

private theorem linkCode_total_of_sound (rtAddr : SymId → Option Nat) (rtDispatch : Nat → Option SymId)
    (hs : SoundRtTable rtAddr rtDispatch) (code : List ObjInstr) :
    ∃ xCode, linkCode rtAddr code = .ok xCode ∧ xCode.length = code.length ∧
      ∀ (i : Nat), match code[i]?, xCode[i]? with
        | some oins, some xins => linkInstr rtAddr oins = .ok xins
        | none, none => True
        | _, _ => False := by
  induction code with
  | nil => exact ⟨[], rfl, rfl, fun i => by simp⟩
  | cons ins rest ih =>
    obtain ⟨xRest, hxRest, hlen, hidx⟩ := ih
    have ⟨xIns, hxIns⟩ : ∃ xIns, linkInstr rtAddr ins = .ok xIns := by
      cases ins with
      | oCallSym sym =>
        obtain ⟨addr, haddr, _⟩ := hs sym
        exact ⟨.xCallAddr addr, by simp [linkInstr, haddr]⟩
      | oPushInt _ | oPushBool _ | oLoadVar _ | oBin _ | oPushBind _
      | oPopBindDiscard | oPopBindPush | oJmpFalse _ | oJmp _ =>
        exact ⟨_, rfl⟩
    refine ⟨xIns :: xRest, ?_, by simp [hlen], ?_⟩
    · simp [linkCode, hxIns, hxRest]
    · intro i
      cases i with
      | zero => simpa using hxIns
      | succ j => simpa using hidx j

private theorem stepExecInstr_eq_stepObjInstr
    (rtAddr : SymId → Option Nat) (rtDispatch : Nat → Option SymId)
    (hs : SoundRtTable rtAddr rtDispatch)
    (oins : ObjInstr) (xins : ExecInstr) (st : MachState)
    (hlink : linkInstr rtAddr oins = .ok xins) :
    stepExecInstr rtDispatch xins st = stepObjInstr oins st := by
  cases oins with
  | oCallSym sym =>
    obtain ⟨addr, haddr, hdisp⟩ := hs sym
    simp [linkInstr, haddr] at hlink
    subst hlink
    simp [stepExecInstr, stepObjInstr, hdisp]
  | oPushInt _ | oPushBool _ | oLoadVar _ | oBin _ | oPushBind _
  | oPopBindDiscard | oPopBindPush | oJmpFalse _ | oJmp _ =>
    simp [linkInstr] at hlink
    subst hlink
    rfl

/-- **Stage 7 (Link) Soundness Theorem**:
    Linking any object file with a sound runtime table always succeeds,
    preserves instruction count, patches all symbolic calls to concrete
    runtime entry points, and preserves exact multi-step machine execution. -/
theorem link_sound (rtAddr : SymId → Option Nat) (rtDispatch : Nat → Option SymId)
    (hs : SoundRtTable rtAddr rtDispatch) (obj : ObjectFile) :
    ∃ exe, linkObject rtAddr rtDispatch obj = .ok exe ∧
      exe.code.length = obj.code.length ∧
      ∀ steps st, runExecSteps exe steps st = runObjSteps obj.code steps st := by
  obtain ⟨xCode, hlc, hlen, hidx⟩ := linkCode_total_of_sound rtAddr rtDispatch hs obj.code
  refine ⟨⟨xCode, rtDispatch⟩, by simp [linkObject, hlc], hlen, ?_⟩
  intro steps
  induction steps with
  | zero => intro st; rfl
  | succ k ih =>
    intro st
    simp only [runExecSteps, runObjSteps]
    have hi := hidx st.pc
    cases ho : obj.code[st.pc]? with
    | none =>
      cases hx : xCode[st.pc]? with
      | none => rfl
      | some _ => simp [ho, hx] at hi
    | some oins =>
      cases hx : xCode[st.pc]? with
      | none => simp [ho, hx] at hi
      | some xins =>
        simp [ho, hx] at hi
        dsimp only
        rw [stepExecInstr_eq_stepObjInstr rtAddr rtDispatch hs oins xins st hi]
        cases stepObjInstr oins st with
        | none => rfl
        | some st' => exact ih st'

/-! ============================================================================
    Part 9: Full 7-Stage Pipeline (`compileChain`) & Master End-to-End Theorem
    ============================================================================ -/

inductive CompileErr where
  | lexErr (e : LexErr)
  | parseErr (e : ParseErr)
  | typeErr
  | nonIntMain (ty : Ty)
  | linkErr (e : LinkErr)
  deriving DecidableEq, Repr

/-- The complete 7-stage Zed verified compilation pipeline:
    `Lex -> Parse -> Check -> Perceus -> Opt -> Codegen -> Link`. -/
def compileChain (src : List Char) : Except CompileErr Executable :=
  match lex src with
  | .error e => .error (.lexErr e)
  | .ok toks =>
    match parse toks with
    | .error e => .error (.parseErr e)
    | .ok ast =>
      match typeCheck [] ast with
      | none => .error .typeErr
      | some .tInt =>
        let pir := elabPerceus [] ast
        let opt := optPExpr pir
        let obj := codegenObj opt
        match linkObject stdRtAddr stdRtDispatch obj with
        | .ok exe => .ok exe
        | .error e => .error (.linkErr e)
      | some ty => .error (.nonIntMain ty)

/-- **Master End-to-End Soundness & Completeness Theorem** for the full 7-stage
    Zed compilation chain (`Lex -> Parse -> Check -> Perceus -> Opt -> Codegen -> Link`).

    Establishes simultaneously:
    1. **End-to-End Compilation Soundness**: For ANY raw source character stream `src`,
       whenever `compileChain src = .ok exe`, there exist the parsed well-typed `ast`,
       integer return value `k`, observable trace `tr`, source heap `sh'`, Perceus
       heap `ph'`, and step count `steps` such that:
         - `lex` and `parse` recover `ast` and `typeCheck [] ast = some .tInt`;
         - source semantics evaluates `ast` to `.vInt k` with trace `tr`;
         - executing the linked executable `exe` for `steps` terminates cleanly at
           `pc = exe.code.length` with `[.vInt k]` on the stack, empty locals, the
           **exact same observable trace `tr`**, zero runtime/RC faults, and
           **zero memory leaks (`totalRC ph' = 0`)**.
    2. **End-to-End Compilation Completeness for Well-Typed Source ASTs**: For ANY
       closed `Int`-typed Zed AST `ast`, rendering `ast` to source characters and
       running `compileChain` succeeds with `.ok exe` and executes to the exact
       source value and trace with zero leaks.
    3. **Stage 1+2 Lex/Parse Exact Round-Trip**.
    4. **Stage 5 Opt Exact Semantic Preservation**. -/
theorem master_zed_end_to_end_safe_compile_chain_soundness :
    -- (1) End-to-End Soundness from raw source characters to linked executable
    (∀ (src : List Char) (exe : Executable),
      compileChain src = .ok exe →
      ∃ (toks : List Tok) (ast : Expr) (k : Int) (sh' : SrcHeap) (ph' : PerceusHeap)
        (tr : List ObsEvent) (steps : Nat),
        lex src = .ok toks ∧
        parse toks = .ok ast ∧
        typeCheck [] ast = some .tInt ∧
        evalSrc [] [] ast = some (.vInt k, sh', tr) ∧
        runExecSteps exe steps ⟨0, [], [], [], []⟩ =
          some ⟨exe.code.length, [.vInt k], [], ph', tr⟩ ∧
        totalRC ph' = 0) ∧
    -- (2) End-to-End Completeness for all well-typed closed `Int` ASTs
    (∀ (ast : Expr),
      typeCheck [] ast = some .tInt →
      ∃ (exe : Executable) (k : Int) (sh' : SrcHeap) (ph' : PerceusHeap)
        (tr : List ObsEvent) (steps : Nat),
        compileChain (renderToks (emitToks ast)) = .ok exe ∧
        evalSrc [] [] ast = some (.vInt k, sh', tr) ∧
        runExecSteps exe steps ⟨0, [], [], [], []⟩ =
          some ⟨exe.code.length, [.vInt k], [], ph', tr⟩ ∧
        totalRC ph' = 0) ∧
    -- (3) Stage 1+2 Lex/Parse exact AST round-trip
    (∀ (e : Expr), ∃ ts, lex (renderToks (emitToks e)) = .ok ts ∧ parse ts = .ok e) ∧
    -- (4) Stage 5 Opt exact semantic preservation
    (∀ (p : PExpr) (ρ : SrcEnv) (ph : PerceusHeap) (v : Val) (ph' : PerceusHeap) (tr : List ObsEvent),
      evalPerceus ρ ph p = some (v, ph', tr) →
      evalPerceus ρ ph (optPExpr p) = some (v, ph', tr)) := by
  refine ⟨?_, ?_, lex_parse_roundtrip, optPExpr_sound⟩
  · -- Proof of (1): End-to-End Soundness
    intro src exe hcomp
    unfold compileChain at hcomp
    cases hlex : lex src with
    | error e => simp [hlex] at hcomp
    | ok toks =>
      cases hparse : parse toks with
      | error e => simp [hlex, hparse] at hcomp
      | ok ast =>
        cases hty : typeCheck [] ast with
        | none => simp [hlex, hparse, hty] at hcomp
        | some ty =>
          cases ty with
          | tBool | tBox => simp [hlex, hparse, hty] at hcomp
          | tInt =>
            simp only [hlex, hparse, hty] at hcomp
            obtain ⟨k, sh', ph', tr, hes, hep, hleak⟩ := perceus_closed_int_zero_leak ast hty
            have hopt := optPExpr_sound (elabPerceus [] ast) [] [] (.vInt k) ph' tr hep
            obtain ⟨steps, hobj⟩ := codegen_sound (optPExpr (elabPerceus [] ast)) (.vInt k) ph' tr hopt
            obtain ⟨exe', hlink, hlen, hrun⟩ :=
              link_sound stdRtAddr stdRtDispatch stdRtTable_sound (codegenObj (optPExpr (elabPerceus [] ast)))
            rw [hlink] at hcomp
            injection hcomp with hexe
            subst hexe
            refine ⟨toks, ast, k, sh', ph', tr, steps, rfl, hparse, hty, hes, ?_, hleak⟩
            rw [hrun steps ⟨0, [], [], [], []⟩, hobj, hlen]
  · -- Proof of (2): End-to-End Completeness
    intro ast hty
    obtain ⟨k, sh', ph', tr, hes, hep, hleak⟩ := perceus_closed_int_zero_leak ast hty
    have hopt := optPExpr_sound (elabPerceus [] ast) [] [] (.vInt k) ph' tr hep
    obtain ⟨steps, hobj⟩ := codegen_sound (optPExpr (elabPerceus [] ast)) (.vInt k) ph' tr hopt
    obtain ⟨exe, hlink, hlen, hrun⟩ :=
      link_sound stdRtAddr stdRtDispatch stdRtTable_sound (codegenObj (optPExpr (elabPerceus [] ast)))
    refine ⟨exe, k, sh', ph', tr, steps, ?_, hes, ?_, hleak⟩
    · unfold compileChain
      rw [lex_renderToks_roundtrip]
      dsimp only
      rw [parse_emitToks_roundtrip]
      dsimp only
      rw [hty]
      dsimp only
      rw [hlink]
    · rw [hrun steps ⟨0, [], [], [], []⟩, hobj, hlen]

/-! ============================================================================
    Part 10: Concrete Negative-Control Counterexample / Refutation Theorems
    ============================================================================ -/

/-- **Negative Control 1 (Lex/Parse Associativity & Delimiter Soundness)**:
    Dropping parenthesization / mis-associating subtraction changes the
    evaluated result (`(10 - 3) - 2 = 5 ≠ 10 - (3 - 2) = 9`), proving that
    unambiguous parse-tree structure is essential for semantic preservation. -/
theorem neg_ctrl_parse_reassociation_breaks_semantics :
    let eLeft  := Expr.eBin .sub (.eBin .sub (.eInt 10) (.eInt 3)) (.eInt 2)
    let eRight := Expr.eBin .sub (.eInt 10) (.eBin .sub (.eInt 3) (.eInt 2))
    ¬ (evalSrc [] [] eLeft = evalSrc [] [] eRight) := by
  decide

/-- **Negative Control 2 (Bypassing Stage 3 `Check`)**:
    Without `typeCheck`, an ill-typed expression `1 + true` reaches evaluation
    and gets stuck (`evalSrc = none`), refuting type-unchecked execution safety. -/
theorem neg_ctrl_bypass_check_causes_stuck_eval :
    let badExpr := Expr.eBin .add (.eInt 1) (.eBool true)
    typeCheck [] badExpr = none ∧
    ¬ (∃ v h' tr, evalSrc [] [] badExpr = some (v, h', tr)) := by
  constructor
  · rfl
  · rintro ⟨v, h', tr, h⟩
    simp [evalSrc] at h

/-- **Negative Control 3 (Perceus Missing `dup` Causes Use-After-Free / Double-Free)**:
    If Stage 4 (`Perceus`) omits `isBox = true` (`rc_dup`) when reading a shared
    boxed variable `x` in `let x = box 7 in (unbox x) + (unbox x)`, the first
    `unbox` frees slot 0 (`rc := 0`) and the second `unbox` faults with `none`. -/
theorem neg_ctrl_perceus_missing_dup_causes_uaf :
    let buggyPerceus : PExpr :=
      .pLet 0 true (.pBox (.pInt 7))
        (.pBin .add (.pUnbox (.pVar 0 false)) (.pUnbox (.pVar 0 false)))
    ¬ (∃ v ph' tr, evalPerceus [] [] buggyPerceus = some (v, ph', tr)) := by
  dsimp only
  rintro ⟨v, ph', tr, h⟩
  simp [evalPerceus, rcAlloc, lookupEnv, rcUnbox] at h

/-- **Negative Control 4 (Perceus Missing `drop` Causes Memory Leak)**:
    If Stage 4 (`Perceus`) omits `isBox = true` (`rc_drop`) on scope exit in
    `let x = box 7 in 42`, execution succeeds with `42` but leaks heap slot 0
    (`totalRC ph' = 1 ≠ 0`), refuting zero-leak soundness without scope drops. -/
theorem neg_ctrl_perceus_missing_drop_causes_leak :
    let leakyPerceus : PExpr := .pLet 0 false (.pBox (.pInt 7)) (.pInt 42)
    ¬ (∃ v ph' tr, evalPerceus [] [] leakyPerceus = some (v, ph', tr) ∧ totalRC ph' = 0) := by
  dsimp only
  rintro ⟨v, ph', tr, hev, hrc⟩
  simp [evalPerceus, rcAlloc] at hev
  rcases hev with ⟨rfl, rfl, rfl⟩
  simp [totalRC] at hrc

/-- **Negative Control 5 (Unsound Stage 5 `Opt` Dropping Purity Guard)**:
    Rewriting `e * 0 ↦ 0` without checking `isPureInt e` drops the observable
    `emit 99` event on `(emit 99) * 0`, violating trace preservation. -/
theorem neg_ctrl_unsound_opt_drops_observable_emit :
    let eWithEffect : PExpr := .pBin .mul (.pEmit (.pInt 99)) (.pInt 0)
    let unsoundFold : PExpr := .pInt 0
    ¬ (evalPerceus [] [] eWithEffect = evalPerceus [] [] unsoundFold) := by
  decide

/-- **Negative Control 6 (Stage 7 `Link` Unresolved Symbol & Address Collision)**:
    (a) Linking an object file containing `.symRtAllocBox` against an incomplete
        runtime symbol table fails with `.error (.unresolvedSymbol .symRtAllocBox)`.
    (b) A colliding runtime table mapping `.symRtAllocBox` and `.symRtEmit` to the
        same address `0x1000` is NOT a `SoundRtTable`. -/
theorem neg_ctrl_link_unresolved_and_collision :
    let incompleteRt : SymId → Option Nat := fun
      | .symRtAllocBox => none
      | s => stdRtAddr s
    let collidingAddr : SymId → Option Nat := fun _ => some 0x1000
    (linkObject incompleteRt stdRtDispatch (codegenObj (.pBox (.pInt 5))) =
      .error (.unresolvedSymbol .symRtAllocBox)) ∧
    ¬ (∃ disp, SoundRtTable collidingAddr disp) := by
  dsimp only
  constructor
  · rfl
  · rintro ⟨disp, hs⟩
    obtain ⟨a1, ha1, hd1⟩ := hs .symRtAllocBox
    obtain ⟨a2, ha2, hd2⟩ := hs .symRtEmit
    simp at ha1 ha2
    subst ha1; subst ha2
    rw [hd1] at hd2
    injection hd2 with h
    contradiction

/-! ============================================================================
    Part 11: Kernel-Checked End-to-End Executable Witnesses (`decide`)
    ============================================================================ -/

/-- End-to-end kernel-checked witness:
    Source string `"( let v0 = ( box ( emit 21 ) ) in ( ( unbox v0 ) + ( unbox v0 ) ) )"`
    compiles through all 7 stages (`Lex -> Parse -> Check -> Perceus -> Opt -> Codegen -> Link`)
    and executes to return value `42`, observable trace `[.emit 21]`, and `totalRC = 0`! -/
def runEndToEndCheck (src : List Char) (steps : Nat) (expVal : Int)
    (expTrace : List ObsEvent) : Bool :=
  match compileChain src with
  | .ok exe =>
    match runExecSteps exe steps ⟨0, [], [], [], []⟩ with
    | some st =>
      (st.pc == exe.code.length) &&
      (st.stack == [.vInt expVal]) &&
      (st.locals == []) &&
      (st.trace == expTrace) &&
      (totalRC st.heap == 0)
    | none => false
  | .error _ => false

theorem witness_end_to_end_boxed_shared_emit :
    runEndToEndCheck
      "( let v0 = ( box ( emit 21 ) ) in ( ( unbox v0 ) + ( unbox v0 ) ) )".toList
      13 42 [.emit 21] = true := by
  decide

/-- End-to-end witness verifying Stage 5 (`Opt`) dead-branch + algebraic folding
    alongside Perceus box allocation and zero-leak cleanup:
    `"( if true then ( ( ( unbox ( box 10 ) ) + 0 ) * 3 ) else ( emit 999 ) )"`
    compiles and runs to `30` with empty trace `[]` and `totalRC = 0`. -/
theorem witness_end_to_end_opt_branch_and_box :
    runEndToEndCheck
      "( if true then ( ( ( unbox ( box 10 ) ) + 0 ) * 3 ) else ( emit 999 ) )".toList
      5 30 [] = true := by
  decide

end ZedVerify.ZedEndToEndSafeCompileChainSound

#print axioms ZedVerify.ZedEndToEndSafeCompileChainSound.master_zed_end_to_end_safe_compile_chain_soundness
