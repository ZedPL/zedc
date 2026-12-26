/-
  Wave w73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexM6M8McpInstallerTtySelectorSound.lean

  CODEX M6/M8 Interactive TTY Agent Selector & Atomic Config Write/Rollback Soundness:
  Formalizes and machine-proves the safety, navigation invariants, non-clobbering schema
  preservation, and atomic backup/rollback semantics of `zedc mcp install`:

    1. Streaming Raw-TTY Byte Decoder (`EscDecoder`) & KeyEvent Model:
       Exact byte-level decoding for `Up`/`Down` (CSI/SS3/vim), `Space`, `Enter` (CR/LF),
       `Ctrl-C`/`Ctrl-D`/`q`/`Q`/standalone-`ESC` cancel, `toggleAll`, `PageUp`/`PageDown`,
       `Home`/`End`.
    2. Interactive TTY Agent Selector State Machine (`CheckboxState`):
       Well-formedness invariant (`CheckboxState.wf`: cursor bounds, viewport clamping,
       scroll window visibility), harness-list identity preservation, terminal phase
       absorption (`.confirmed`/`.cancelled` are absorbing), `.space` involution,
       `.up`/`.down` cursor inversion, and `.cancel` zero-mutation.
    3. Multi-Schema Agent Harness Config Model (`McpConfigFmt` across all 21 JSON/JSONC,
       TOML, YAML, and manual dialects):
       Non-clobbering upsert (`upsertZed`) and removal (`removeZed`) preserving all
       non-`"zed"` user entries verbatim, upsert idempotence, and fail-closed rejection
       on malformed/corrupt configs.
    4. Atomic Config Write, Verified Backup & Exact Rollback (`atomicInstallOne`,
       `rollbackFromBackup`, `runInstallerSession`):
       Dry-run zero-write, backup-write/verification failure isolation, atomic write
       failure preservation, exact rollback recovery to the original pre-install config,
       disjoint-path frame preservation, headless non-TTY fail-closed gate, `Ctrl-C`
       cancel zero-write, and single-selection isolation.
    5. Concrete Executable Witnesses & 4 Fail-Closed Negative-Control Counterexamples
       (`decide`/`rfl`).
    6. Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexM6M8McpInstallerTtySelectorSound.lean
-/

namespace ZedVerify.CodexM6M8McpInstallerTtySelectorSound

/-! ## Section 1: Streaming Raw-TTY Byte Decoder (`EscDecoder`) & KeyEvent Model -/

/-- Decoded keyboard navigation/selection event matching `zed/selfhost/zedc_full/mcp_tui_checkbox.zed`. -/
inductive KeyEvent where
  | up
  | down
  | space
  | enter
  | cancel
  | toggleAll
  | pageUp
  | pageDown
  | home
  | end
  | noop
  deriving DecidableEq, Repr

/-- Streaming byte-level parser mode for raw terminal ESC / CSI / SS3 sequences. -/
inductive EscMode where
  | escGround
  | escSeen
  | escCsi
  | escCsiDigit (d : Nat)
  | escSs3
  deriving DecidableEq, Repr

/-- Decode one ground-state raw terminal byte into `(nextMode, event)`. -/
def decodeGroundByte (b : Nat) : EscMode × KeyEvent :=
  if b == 27 then (.escSeen, .noop)
  else if b == 3 || b == 4 || b == 113 || b == 81 then (.escGround, .cancel)
  else if b == 13 || b == 10 then (.escGround, .enter)
  else if b == 32 then (.escGround, .space)
  else if b == 107 || b == 75 then (.escGround, .up)
  else if b == 106 || b == 74 then (.escGround, .down)
  else if b == 97 || b == 65 then (.escGround, .toggleAll)
  else if b == 103 then (.escGround, .home)
  else if b == 71 then (.escGround, .end)
  else (.escGround, .noop)

/-- Feed one raw terminal byte into the streaming ESC/CSI/SS3 decoder. -/
def escFeed (mode : EscMode) (b : Nat) : EscMode × KeyEvent :=
  match mode with
  | .escGround => decodeGroundByte b
  | .escSeen =>
      if b == 91 then (.escCsi, .noop)
      else if b == 79 then (.escSs3, .noop)
      else if b == 27 then (.escGround, .cancel)
      else decodeGroundByte b
  | .escCsi =>
      if b == 65 then (.escGround, .up)
      else if b == 66 then (.escGround, .down)
      else if b == 72 then (.escGround, .home)
      else if b == 70 then (.escGround, .end)
      else if b == 49 || b == 52 || b == 53 || b == 54 then (.escCsiDigit b, .noop)
      else (.escGround, .noop)
  | .escCsiDigit d =>
      if b == 126 then
        let ev : KeyEvent :=
          if d == 53 then .pageUp
          else if d == 54 then .pageDown
          else if d == 49 then .home
          else if d == 52 then .end
          else .noop
        (.escGround, ev)
      else
        (.escGround, .noop)
  | .escSs3 =>
      let ev : KeyEvent :=
        if b == 65 then .up
        else if b == 66 then .down
        else if b == 72 then .home
        else if b == 70 then .end
        else .noop
      (.escGround, ev)

/-- Flush a pending standalone ESC byte (EOF / timeout) as `.cancel`. -/
def escFlush : EscMode → EscMode × KeyEvent
  | .escSeen => (.escGround, .cancel)
  | _        => (.escGround, .noop)

/-- Decode a byte stream into non-`.noop` `KeyEvent`s. -/
def decodeKeyBytesAux (mode : EscMode) (acc : List KeyEvent) : List Nat → List KeyEvent
  | [] =>
      let (_, tailEv) := escFlush mode
      match tailEv with
      | .noop => acc.reverse
      | ev    => (ev :: acc).reverse
  | b :: rest =>
      let (mode', ev) := escFeed mode b
      match ev with
      | .noop => decodeKeyBytesAux mode' acc rest
      | ev    => decodeKeyBytesAux mode' (ev :: acc) rest

def decodeKeyBytes (bs : List Nat) : List KeyEvent :=
  decodeKeyBytesAux .escGround [] bs

/-- Theorem 1: Standard TTY byte sequences decode to exact expected `KeyEvent` traces
    (`Up`, `Down`, `Space`, `Enter`, `Ctrl-C`, standalone `ESC`, and the M8 `Down+Space+Enter` script). -/
theorem decodeKeyBytes_canonical_sequences :
    decodeKeyBytes [27, 91, 65] = [.up] ∧
    decodeKeyBytes [27, 91, 66] = [.down] ∧
    decodeKeyBytes [27, 79, 65] = [.up] ∧
    decodeKeyBytes [27, 79, 66] = [.down] ∧
    decodeKeyBytes [32, 13] = [.space, .enter] ∧
    decodeKeyBytes [3] = [.cancel] ∧
    decodeKeyBytes [27] = [.cancel] ∧
    decodeKeyBytes [27, 91, 66, 32, 13] = [.down, .space, .enter] := by
  decide

/-! ## Section 2: Interactive TTY Agent Selector State Machine (`CheckboxState`) -/

/-- Lifecycle phase of an interactive checkbox session. -/
inductive CheckboxPhase where
  | active
  | confirmed
  | cancelled
  deriving DecidableEq, Repr

/-- Single selectable AI coding agent harness entry. -/
structure CheckboxItem where
  id         : Nat
  detected   : Bool
  configured : Bool
  checked    : Bool
  deriving DecidableEq, Repr

/-- Pure immutable state machine for the interactive console checkbox selector. -/
structure CheckboxState where
  items        : List CheckboxItem
  cursor       : Nat
  scrollTop    : Nat
  viewportRows : Nat
  phase        : CheckboxPhase
  deriving DecidableEq, Repr

/-- Clamped viewport row count from `itemCount` and `termRows` (`minViewport = 3`, `chromeRows = 10`). -/
def computeViewport (itemCount termRows : Nat) : Nat :=
  let avail := termRows - 10
  let clamped := if avail < 3 then 3 else avail
  if itemCount == 0 then 1
  else if clamped > itemCount then itemCount
  else clamped

/-- Initialize a `CheckboxState` in `.active` phase at `cursor = 0`, `scrollTop = 0`. -/
def checkboxInit (items : List CheckboxItem) (termRows : Nat) : CheckboxState :=
  { items        := items
    cursor       := 0
    scrollTop    := 0
    viewportRows := computeViewport items.length termRows
    phase        := .active }

/-- Adjust `scrollTop` so `cursor` stays visible within `[scrollTop, scrollTop + vp - 1]`
    and `scrollTop ≤ total - vp` (when `total ≥ vp`). -/
def clampScroll (cursor scrollTop vp total : Nat) : Nat :=
  let maxTop := total - vp
  let s1 :=
    if cursor < scrollTop then cursor
    else if cursor ≥ scrollTop + vp then cursor - vp + 1
    else scrollTop
  if s1 > maxTop then maxTop else s1

/-- Toggle the `checked` flag of item at index `idx` (preserving all other items and IDs). -/
def toggleAt : List CheckboxItem → Nat → List CheckboxItem
  | [], _          => []
  | it :: xs, 0    => { it with checked := !it.checked } :: xs
  | it :: xs, k+1  => it :: toggleAt xs k

/-- Toggle all items: uncheck all iff every item is currently checked; otherwise check all. -/
def toggleAll (items : List CheckboxItem) : List CheckboxItem :=
  let allOn := items.all (fun it => it.checked)
  let target := !allOn
  items.map (fun it => { it with checked := target })

/-- Single transition of the interactive TTY checkbox state machine. -/
def checkboxStep (st : CheckboxState) (ev : KeyEvent) : CheckboxState :=
  match st.phase with
  | .confirmed => st
  | .cancelled => st
  | .active =>
      let n := st.items.length
      match ev with
      | .noop => st
      | .enter => { st with phase := .confirmed }
      | .cancel => { st with phase := .cancelled }
      | .space =>
          if n == 0 then st
          else { st with items := toggleAt st.items st.cursor }
      | .toggleAll =>
          if n == 0 then st
          else { st with items := toggleAll st.items }
      | .up =>
          if n == 0 then st
          else
            let nc := if st.cursor > 0 then st.cursor - 1 else n - 1
            let ns := clampScroll nc st.scrollTop st.viewportRows n
            { st with cursor := nc, scrollTop := ns }
      | .down =>
          if n == 0 then st
          else
            let nc := if st.cursor + 1 < n then st.cursor + 1 else 0
            let ns := clampScroll nc st.scrollTop st.viewportRows n
            { st with cursor := nc, scrollTop := ns }
      | .pageUp =>
          if n == 0 then st
          else
            let nc := if st.cursor ≥ st.viewportRows then st.cursor - st.viewportRows else 0
            let ns := clampScroll nc st.scrollTop st.viewportRows n
            { st with cursor := nc, scrollTop := ns }
      | .pageDown =>
          if n == 0 then st
          else
            let rawC := st.cursor + st.viewportRows
            let nc := if rawC < n then rawC else n - 1
            let ns := clampScroll nc st.scrollTop st.viewportRows n
            { st with cursor := nc, scrollTop := ns }
      | .home =>
          if n == 0 then st
          else { st with cursor := 0, scrollTop := 0 }
      | .end =>
          if n == 0 then st
          else
            let nc := n - 1
            let ns := clampScroll nc st.scrollTop st.viewportRows n
            { st with cursor := nc, scrollTop := ns }

/-- Execute a finite trace of `KeyEvent`s. -/
def checkboxRun (st : CheckboxState) (evs : List KeyEvent) : CheckboxState :=
  evs.foldl checkboxStep st

/-- Ordered list of harness IDs currently checked in `st`. -/
def selectedIds (st : CheckboxState) : List Nat :=
  (st.items.filter (fun it => it.checked)).map (fun it => it.id)

/-- Structural well-formedness invariant for `CheckboxState`:
    1. Viewport has at least 1 row (`viewportRows ≥ 1`).
    2. For empty item lists, `cursor = 0` and `scrollTop = 0`.
    3. For non-empty item lists: `viewportRows ≤ items.length`, `cursor < items.length`,
       `scrollTop ≤ cursor < scrollTop + viewportRows`, and `scrollTop + viewportRows ≤ items.length`. -/
def CheckboxState.wf (st : CheckboxState) : Prop :=
  st.viewportRows ≥ 1 ∧
  (st.items.length = 0 → st.cursor = 0 ∧ st.scrollTop = 0) ∧
  (st.items.length > 0 →
    st.viewportRows ≤ st.items.length ∧
    st.cursor < st.items.length ∧
    st.scrollTop ≤ st.cursor ∧
    st.cursor < st.scrollTop + st.viewportRows ∧
    st.scrollTop + st.viewportRows ≤ st.items.length)

private theorem toggleAt_length (items : List CheckboxItem) (idx : Nat) :
    (toggleAt items idx).length = items.length := by
  induction items generalizing idx with
  | nil => rfl
  | cons it xs ih =>
      cases idx with
      | zero => rfl
      | succ k => simp [toggleAt, ih k]

private theorem toggleAt_map_id (items : List CheckboxItem) (idx : Nat) :
    (toggleAt items idx).map (fun it => it.id) = items.map (fun it => it.id) := by
  induction items generalizing idx with
  | nil => rfl
  | cons it xs ih =>
      cases idx with
      | zero => rfl
      | succ k => simp [toggleAt, ih k]

private theorem toggleAt_involutive (items : List CheckboxItem) (idx : Nat) :
    toggleAt (toggleAt items idx) idx = items := by
  induction items generalizing idx with
  | nil => rfl
  | cons it xs ih =>
      cases idx with
      | zero =>
          cases it with
          | mk id det cfg chk =>
              cases chk <;> rfl
      | succ k => simp [toggleAt, ih k]

private theorem toggleAll_length (items : List CheckboxItem) :
    (toggleAll items).length = items.length := by
  simp [toggleAll]

private theorem toggleAll_map_id (items : List CheckboxItem) :
    (toggleAll items).map (fun it => it.id) = items.map (fun it => it.id) := by
  simp [toggleAll]

private theorem clampScroll_bounds
    (cursor scrollTop vp total : Nat)
    (hvp1 : vp ≥ 1) (hvpLe : vp ≤ total) (hc : cursor < total) :
    clampScroll cursor scrollTop vp total ≤ cursor ∧
    cursor < clampScroll cursor scrollTop vp total + vp ∧
    clampScroll cursor scrollTop vp total + vp ≤ total := by
  unfold clampScroll
  dsimp only
  by_cases h1 : cursor < scrollTop
  · simp only [h1, ↓reduceIte]
    by_cases hmax : cursor > total - vp
    · simp only [hmax, ↓reduceIte]
      omega
    · simp only [hmax, ↓reduceIte]
      omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : cursor ≥ scrollTop + vp
    · simp only [h2, ↓reduceIte]
      by_cases hmax : cursor - vp + 1 > total - vp
      · simp only [hmax, ↓reduceIte]
        omega
      · simp only [hmax, ↓reduceIte]
        omega
    · simp only [h2, ↓reduceIte]
      by_cases hmax : scrollTop > total - vp
      · simp only [hmax, ↓reduceIte]
        omega
      · simp only [hmax, ↓reduceIte]
        omega

/-- Theorem 2: `checkboxInit` always produces a well-formed `CheckboxState`. -/
theorem checkboxInit_wf (items : List CheckboxItem) (termRows : Nat) :
    (checkboxInit items termRows).wf := by
  unfold CheckboxState.wf checkboxInit computeViewport
  dsimp only
  by_cases h0 : items.length = 0
  · simp [h0]
  · have hpos : items.length > 0 := Nat.pos_of_ne_zero h0
    have hbeq : (items.length == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    split <;> split <;> refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Theorem 3: Every `checkboxStep` preserves the exact number of harnesses and their ordered IDs. -/
theorem checkboxStep_preserves_length_and_ids (st : CheckboxState) (ev : KeyEvent) :
    (checkboxStep st ev).items.length = st.items.length ∧
    (checkboxStep st ev).items.map (fun it => it.id) = st.items.map (fun it => it.id) := by
  unfold checkboxStep
  cases st.phase with
  | confirmed => exact ⟨rfl, rfl⟩
  | cancelled => exact ⟨rfl, rfl⟩
  | active =>
      cases ev <;> dsimp only
      all_goals
        try exact ⟨rfl, rfl⟩
        try (split <;> simp [toggleAt_length, toggleAt_map_id, toggleAll_length, toggleAll_map_id])

/-- Theorem 4: Every `checkboxStep` preserves `CheckboxState.wf` (cursor bounds & viewport visibility). -/
theorem checkboxStep_preserves_wf (st : CheckboxState) (ev : KeyEvent) (hwf : st.wf) :
    (checkboxStep st ev).wf := by
  rcases hwf with ⟨hvp1, hEmpty, hNonEmpty⟩
  unfold checkboxStep
  cases hph : st.phase with
  | confirmed => exact ⟨hvp1, hEmpty, hNonEmpty⟩
  | cancelled => exact ⟨hvp1, hEmpty, hNonEmpty⟩
  | active =>
      cases ev with
      | noop => exact ⟨hvp1, hEmpty, hNonEmpty⟩
      | enter => exact ⟨hvp1, hEmpty, hNonEmpty⟩
      | cancel => exact ⟨hvp1, hEmpty, hNonEmpty⟩
      | space =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            unfold CheckboxState.wf
            simp only [toggleAt_length]
            exact ⟨hvp1, hEmpty, hNonEmpty⟩
      | toggleAll =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            unfold CheckboxState.wf
            simp only [toggleAll_length]
            exact ⟨hvp1, hEmpty, hNonEmpty⟩
      | up =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
            have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rcases hNonEmpty hpos with ⟨hvpLe, hc, _, _, _⟩
            have hnc : (if st.cursor > 0 then st.cursor - 1 else st.items.length - 1) < st.items.length := by
              split <;> omega
            have hcs := clampScroll_bounds _ st.scrollTop st.viewportRows st.items.length hvp1 hvpLe hnc
            refine ⟨hvp1, fun hz => absurd hz h0, fun _ => ⟨hvpLe, hnc, hcs.1, hcs.2.1, hcs.2.2⟩⟩
      | down =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
            have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rcases hNonEmpty hpos with ⟨hvpLe, hc, _, _, _⟩
            have hnc : (if st.cursor + 1 < st.items.length then st.cursor + 1 else 0) < st.items.length := by
              split <;> omega
            have hcs := clampScroll_bounds _ st.scrollTop st.viewportRows st.items.length hvp1 hvpLe hnc
            refine ⟨hvp1, fun hz => absurd hz h0, fun _ => ⟨hvpLe, hnc, hcs.1, hcs.2.1, hcs.2.2⟩⟩
      | pageUp =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
            have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rcases hNonEmpty hpos with ⟨hvpLe, hc, _, _, _⟩
            have hnc : (if st.cursor ≥ st.viewportRows then st.cursor - st.viewportRows else 0) < st.items.length := by
              split <;> omega
            have hcs := clampScroll_bounds _ st.scrollTop st.viewportRows st.items.length hvp1 hvpLe hnc
            refine ⟨hvp1, fun hz => absurd hz h0, fun _ => ⟨hvpLe, hnc, hcs.1, hcs.2.1, hcs.2.2⟩⟩
      | pageDown =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
            have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rcases hNonEmpty hpos with ⟨hvpLe, hc, _, _, _⟩
            have hnc : (if st.cursor + st.viewportRows < st.items.length
                        then st.cursor + st.viewportRows else st.items.length - 1) < st.items.length := by
              split <;> omega
            have hcs := clampScroll_bounds _ st.scrollTop st.viewportRows st.items.length hvp1 hvpLe hnc
            refine ⟨hvp1, fun hz => absurd hz h0, fun _ => ⟨hvpLe, hnc, hcs.1, hcs.2.1, hcs.2.2⟩⟩
      | home =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
            have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rcases hNonEmpty hpos with ⟨hvpLe, _, _, _, _⟩
            refine ⟨hvp1, fun hz => absurd hz h0, fun _ => ?_⟩
            dsimp only
            omega
      | «end» =>
          dsimp only
          by_cases h0 : st.items.length = 0
          · simp [h0]; exact ⟨hvp1, hEmpty, hNonEmpty⟩
          · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
            have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            rcases hNonEmpty hpos with ⟨hvpLe, _, _, _, _⟩
            have hnc : st.items.length - 1 < st.items.length := by omega
            have hcs := clampScroll_bounds _ st.scrollTop st.viewportRows st.items.length hvp1 hvpLe hnc
            refine ⟨hvp1, fun hz => absurd hz h0, fun _ => ⟨hvpLe, hnc, hcs.1, hcs.2.1, hcs.2.2⟩⟩

/-- Theorem 5: Multi-step execution `checkboxRun` preserves `CheckboxState.wf` for any event trace. -/
theorem checkboxRun_preserves_wf (st : CheckboxState) (evs : List KeyEvent) (hwf : st.wf) :
    (checkboxRun st evs).wf := by
  induction evs generalizing st with
  | nil => exact hwf
  | cons ev rest ih =>
      exact ih (checkboxStep st ev) (checkboxStep_preserves_wf st ev hwf)

/-- Theorem 6: Terminal phases (`.confirmed` and `.cancelled`) are strictly absorbing for all keys. -/
theorem checkboxStep_terminal_absorbing (st : CheckboxState) (ev : KeyEvent)
    (hterm : st.phase ≠ .active) :
    checkboxStep st ev = st := by
  unfold checkboxStep
  cases hph : st.phase with
  | active => exact absurd hph hterm
  | confirmed => rfl
  | cancelled => rfl

/-- Theorem 7: Multi-step terminal absorption — once confirmed or cancelled, trailing keystrokes
    cannot alter phase, cursor, or selected harnesses. -/
theorem checkboxRun_terminal_absorbing (st : CheckboxState) (evs : List KeyEvent)
    (hterm : st.phase ≠ .active) :
    checkboxRun st evs = st := by
  induction evs with
  | nil => rfl
  | cons ev rest ih =>
      simp only [checkboxRun, List.foldl_cons, checkboxStep_terminal_absorbing st ev hterm]
      exact ih

/-- Theorem 8: Pressing `Space` twice is strictly involutive (`checkboxStep (checkboxStep st .space) .space = st`). -/
theorem checkboxStep_space_involutive (st : CheckboxState) :
    checkboxStep (checkboxStep st .space) .space = st := by
  cases st with
  | mk items cur scr vp ph =>
      cases ph with
      | confirmed => rfl
      | cancelled => rfl
      | active =>
          unfold checkboxStep
          dsimp only
          by_cases h0 : items.length = 0
          · simp [h0]
          · have hbeq : (items.length == 0) = false := beq_false_of_ne h0
            have hlen : (toggleAt items cur).length = items.length := toggleAt_length _ _
            have hbeq2 : ((toggleAt items cur).length == 0) = false := by
              rw [hlen]; exact hbeq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hbeq2, toggleAt_involutive]

/-- Theorem 9: `Down` followed by `Up` (and `Up` followed by `Down`) restores the exact cursor
    index on any well-formed active state (including wrap-around at `0` and `n - 1`). -/
theorem checkboxStep_down_up_cursor_inverse (st : CheckboxState)
    (hact : st.phase = .active) (hwf : st.wf) :
    (checkboxStep (checkboxStep st .down) .up).cursor = st.cursor ∧
    (checkboxStep (checkboxStep st .up) .down).cursor = st.cursor := by
  rcases hwf with ⟨_, hEmpty, hNonEmpty⟩
  by_cases h0 : st.items.length = 0
  · simp [checkboxStep, hact, h0]
  · have hpos : st.items.length > 0 := Nat.pos_of_ne_zero h0
    have hbeq : (st.items.length == 0) = false := beq_false_of_ne h0
    rcases hNonEmpty hpos with ⟨_, hc, _, _, _⟩
    constructor
    · simp only [checkboxStep, hact, hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : st.cursor + 1 < st.items.length
      · simp only [hlt, ↓reduceIte]
        have hgt : st.cursor + 1 > 0 := Nat.succ_pos _
        simp only [hgt, ↓reduceIte]
        omega
      · simp only [hlt, ↓reduceIte]
        have hnotgt : ¬ (0 > 0) := by omega
        simp only [hnotgt, ↓reduceIte]
        omega
    · simp only [checkboxStep, hact, hbeq, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : st.cursor > 0
      · simp only [hgt, ↓reduceIte]
        have hlt : st.cursor - 1 + 1 < st.items.length := by omega
        simp only [hlt, ↓reduceIte]
        omega
      · simp only [hgt, ↓reduceIte]
        have hnotlt : ¬ (st.items.length - 1 + 1 < st.items.length) := by omega
        simp only [hnotlt, ↓reduceIte]
        omega

/-! ## Section 3: Supported Agent Harness JSON/TOML/YAML Schema Preservation (`CODEX M6`) -/

/-- All 21 wire format dialects supported by `zed/selfhost/zedc_full/mcp_install_types.zed`. -/
inductive McpConfigFmt where
  | jsonMcpServers
  | jsonClaudeCode
  | jsonStrictMcpServers
  | jsonVsCodeServers
  | jsonCopilotCli
  | jsonCommandCode
  | jsonOpenCodeMcp
  | jsonKiloMcp
  | jsonFxMcp
  | jsonStdioTyped
  | jsonPiStrict
  | jsonZCode
  | jsonZedEditor
  | jsonAmpMcp
  | jsonMuseMcp
  | tomlCodex
  | tomlVibe
  | yamlGoose
  | yamlHermes
  | yamlDshCordis
  | unsupportedManual
  deriving DecidableEq, Repr

/-- Top-level serialization family of a harness config format. -/
inductive McpSchemaFamily where
  | json
  | toml
  | yaml
  | manual
  deriving DecidableEq, Repr

def McpConfigFmt.family : McpConfigFmt → McpSchemaFamily
  | .tomlCodex | .tomlVibe => .toml
  | .yamlGoose | .yamlHermes | .yamlDshCordis => .yaml
  | .unsupportedManual => .manual
  | _ => .json

/-- Canonical reserved key ID for the `"zed"` MCP server registration (`0`).
    All other user-defined MCP servers and config sections have `key ≠ ZED_KEY`. -/
def ZED_KEY : Nat := 0

/-- Single key/value entry inside a parsed JSON/TOML/YAML harness configuration. -/
structure ConfigEntry where
  key     : Nat
  payload : Nat
  deriving DecidableEq, Repr

/-- Parsed harness config document preserving schema dialect, parse validity, and entries. -/
structure ConfigDoc where
  fmt        : McpConfigFmt
  wellFormed : Bool
  entries    : List ConfigEntry
  deriving DecidableEq, Repr

/-- Lookup the first payload bound to `k` in an entry list. -/
def entriesLookup (k : Nat) : List ConfigEntry → Option Nat
  | [] => none
  | e :: rest => if e.key == k then some e.payload else entriesLookup k rest

/-- Lookup key `k` in `doc`. -/
def docLookup (doc : ConfigDoc) (k : Nat) : Option Nat :=
  entriesLookup k doc.entries

/-- Non-clobbering key upsert on an entry list: updates `k` in place if present,
    or appends `{ key := k, payload := p }` if absent; never alters any `e.key ≠ k`. -/
def entriesUpsert (k p : Nat) : List ConfigEntry → List ConfigEntry
  | [] => [{ key := k, payload := p }]
  | e :: rest =>
      if e.key == k then { e with payload := p } :: rest
      else e :: entriesUpsert k p rest

/-- Non-clobbering removal of all entries with key `k`; preserves all `e.key ≠ k`. -/
def entriesRemove (k : Nat) : List ConfigEntry → List ConfigEntry
  | [] => []
  | e :: rest =>
      if e.key == k then entriesRemove k rest
      else e :: entriesRemove k rest

/-- Non-clobbering upsert of the `"zed"` MCP server entry across all 21 harness schemas.
    Fails closed (`none`) on `.unsupportedManual` or malformed (`wellFormed = false`) documents. -/
def upsertZed (doc : ConfigDoc) (zedPayload : Nat) : Option (ConfigDoc × Bool) :=
  if doc.fmt == .unsupportedManual || !doc.wellFormed then
    none
  else
    let newEntries := entriesUpsert ZED_KEY zedPayload doc.entries
    let changed := newEntries != doc.entries
    some ({ doc with entries := newEntries }, changed)

/-- Non-clobbering removal of the `"zed"` MCP server entry across all 21 harness schemas.
    Fails closed (`none`) on malformed documents. -/
def removeZed (doc : ConfigDoc) : Option (ConfigDoc × Bool) :=
  if !doc.wellFormed then
    none
  else if doc.fmt == .unsupportedManual then
    some (doc, false)
  else
    let newEntries := entriesRemove ZED_KEY doc.entries
    let changed := newEntries != doc.entries
    some ({ doc with entries := newEntries }, changed)

private theorem entriesLookup_upsert_eq (k p : Nat) (es : List ConfigEntry) :
    entriesLookup k (entriesUpsert k p es) = some p := by
  induction es with
  | nil => simp [entriesUpsert, entriesLookup]
  | cons e rest ih =>
      unfold entriesUpsert
      by_cases h : e.key = k
      · have hbeq : (e.key == k) = true := beq_iff_eq.mpr h
        simp [hbeq, entriesLookup]
      · have hbeq : (e.key == k) = false := beq_false_of_ne h
        simp [hbeq, entriesLookup, ih]

private theorem entriesLookup_upsert_ne (k k' p : Nat) (hne : k' ≠ k) (es : List ConfigEntry) :
    entriesLookup k' (entriesUpsert k p es) = entriesLookup k' es := by
  induction es with
  | nil =>
      have hbeq : (k == k') = false := beq_false_of_ne (Ne.symm hne)
      simp [entriesUpsert, entriesLookup, hbeq]
  | cons e rest ih =>
      unfold entriesUpsert
      by_cases h : e.key = k
      · have hbeq : (e.key == k) = true := beq_iff_eq.mpr h
        have hbeq' : (e.key == k') = false := beq_false_of_ne (by rw [h]; exact Ne.symm hne)
        simp [hbeq, entriesLookup, hbeq']
      · have hbeq : (e.key == k) = false := beq_false_of_ne h
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, entriesLookup]
        by_cases h2 : e.key = k'
        · have hbeq2 : (e.key == k') = true := beq_iff_eq.mpr h2
          simp [hbeq2]
        · have hbeq2 : (e.key == k') = false := beq_false_of_ne h2
          simp [hbeq2, ih]

private theorem entriesUpsert_idempotent (k p : Nat) (es : List ConfigEntry) :
    entriesUpsert k p (entriesUpsert k p es) = entriesUpsert k p es := by
  induction es with
  | nil => simp [entriesUpsert]
  | cons e rest ih =>
      unfold entriesUpsert
      by_cases h : e.key = k
      · have hbeq : (e.key == k) = true := beq_iff_eq.mpr h
        simp [hbeq, entriesUpsert]
      · have hbeq : (e.key == k) = false := beq_false_of_ne h
        simp [hbeq, entriesUpsert, ih]

private theorem entriesLookup_remove_eq (k : Nat) (es : List ConfigEntry) :
    entriesLookup k (entriesRemove k es) = none := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      unfold entriesRemove
      by_cases h : e.key = k
      · have hbeq : (e.key == k) = true := beq_iff_eq.mpr h
        simp [hbeq, ih]
      · have hbeq : (e.key == k) = false := beq_false_of_ne h
        simp [hbeq, entriesLookup, ih]

private theorem entriesLookup_remove_ne (k k' : Nat) (hne : k' ≠ k) (es : List ConfigEntry) :
    entriesLookup k' (entriesRemove k es) = entriesLookup k' es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      unfold entriesRemove
      by_cases h : e.key = k
      · have hbeq : (e.key == k) = true := beq_iff_eq.mpr h
        have hbeq' : (e.key == k') = false := beq_false_of_ne (by rw [h]; exact Ne.symm hne)
        simp [hbeq, entriesLookup, hbeq', ih]
      · have hbeq : (e.key == k) = false := beq_false_of_ne h
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, entriesLookup]
        by_cases h2 : e.key = k'
        · have hbeq2 : (e.key == k') = true := beq_iff_eq.mpr h2
          simp [hbeq2]
        · have hbeq2 : (e.key == k') = false := beq_false_of_ne h2
          simp [hbeq2, ih]

/-- Theorem 10: Non-clobbering upsert soundness across ALL supported JSON/TOML/YAML schemas —
    inserts/updates `ZED_KEY`, preserves every non-`"zed"` user entry verbatim, and preserves
    schema dialect and well-formedness. -/
theorem upsertZed_non_clobbering_sound
    (doc doc' : ConfigDoc) (zedPayload : Nat) (changed : Bool)
    (hup : upsertZed doc zedPayload = some (doc', changed)) :
    doc'.fmt = doc.fmt ∧
    doc'.wellFormed = true ∧
    docLookup doc' ZED_KEY = some zedPayload ∧
    (∀ k, k ≠ ZED_KEY → docLookup doc' k = docLookup doc k) := by
  unfold upsertZed at hup
  by_cases hbad : (doc.fmt == .unsupportedManual || !doc.wellFormed) = true
  · simp [hbad] at hup
  · have hwf : doc.wellFormed = true := by
      cases h : doc.wellFormed
      · simp [h] at hbad
      · rfl
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hup
    rcases hup with ⟨hdoc, _⟩
    subst hdoc
    refine ⟨rfl, hwf, entriesLookup_upsert_eq ZED_KEY zedPayload doc.entries, ?_⟩
    intro k hne
    exact entriesLookup_upsert_ne ZED_KEY k zedPayload hne doc.entries

/-- Theorem 11: Idempotence of `upsertZed` across all JSON/TOML/YAML schemas — a second upsert
    with the same payload returns `(doc', false)` (`changed = false`). -/
theorem upsertZed_idempotent
    (doc doc' : ConfigDoc) (zedPayload : Nat) (changed : Bool)
    (hup : upsertZed doc zedPayload = some (doc', changed)) :
    upsertZed doc' zedPayload = some (doc', false) := by
  unfold upsertZed at hup
  by_cases hbad : (doc.fmt == .unsupportedManual || !doc.wellFormed) = true
  · simp [hbad] at hup
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hup
    rcases hup with ⟨hdoc, _⟩
    subst hdoc
    unfold upsertZed
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, entriesUpsert_idempotent, bne_self_eq_false]

/-- Theorem 12: Malformed/corrupt configs fail closed under both `upsertZed` and `removeZed`. -/
theorem corrupt_config_fails_closed (doc : ConfigDoc) (zedPayload : Nat)
    (hcorrupt : doc.wellFormed = false) :
    upsertZed doc zedPayload = none ∧ removeZed doc = none := by
  simp [upsertZed, removeZed, hcorrupt]

/-- Theorem 13: Non-clobbering uninstall soundness across all JSON/TOML/YAML schemas —
    removes `ZED_KEY` while preserving every non-`"zed"` user entry verbatim. -/
theorem removeZed_non_clobbering_sound
    (doc doc' : ConfigDoc) (changed : Bool)
    (hfmt : doc.fmt ≠ .unsupportedManual)
    (hrem : removeZed doc = some (doc', changed)) :
    docLookup doc' ZED_KEY = none ∧
    (∀ k, k ≠ ZED_KEY → docLookup doc' k = docLookup doc k) := by
  unfold removeZed at hrem
  by_cases hwf : doc.wellFormed = false
  · simp [hwf] at hrem
  · have hwfT : doc.wellFormed = true := by
      cases h : doc.wellFormed
      · exact absurd h hwf
      · rfl
    have hbeq : (doc.fmt == .unsupportedManual) = false := beq_false_of_ne hfmt
    simp only [hwfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbeq,
      Option.some.injEq, Prod.mk.injEq] at hrem
    rcases hrem with ⟨hdoc, _⟩
    subst hdoc
    exact ⟨entriesLookup_remove_eq ZED_KEY doc.entries,
           fun k hne => entriesLookup_remove_ne ZED_KEY k hne doc.entries⟩

/-! ## Section 4: Atomic Config Write, Verified Backup & Exact Rollback (`CODEX M6/M8`) -/

/-- Pure filesystem model with explicit read/write/verification fault injection. -/
structure FsState where
  files    : Nat → Option ConfigDoc
  readOk   : Nat → Bool
  writeOk  : Nat → Bool
  verifyOk : Nat → Bool

/-- Functional update of a single path in `FsState`. -/
def FsState.writeFile (fs : FsState) (path : Nat) (doc : ConfigDoc) : FsState :=
  { fs with files := fun p => if p == path then some doc else fs.files p }

/-- Outcome status for installing one harness. -/
inductive WriteOutcome where
  | installed
  | upToDate
  | dryRun
  | manual
  | failed
  deriving DecidableEq, Repr

/-- Atomic backup-verified installation for one harness (`cfgPath`, `bkpPath`, `fmt`):
    1. Manual harnesses perform zero writes.
    2. Read errors fail closed with zero writes.
    3. Corrupt configs fail closed with zero writes.
    4. Up-to-date configs and `--dry-run` perform zero writes.
    5. Existing configs require BOTH backup write AND readback verification BEFORE touching `cfgPath`.
    6. Atomic write failure on `cfgPath` leaves `cfgPath` unchanged while retaining verified backup. -/
def atomicInstallOne
    (fs : FsState) (cfgPath bkpPath : Nat) (fmt : McpConfigFmt)
    (zedPayload : Nat) (dryRun : Bool) : FsState × WriteOutcome :=
  if fmt == .unsupportedManual then
    (fs, .manual)
  else if !fs.readOk cfgPath then
    (fs, .failed)
  else
    let existing := fs.files cfgPath
    let baseDoc : ConfigDoc :=
      match existing with
      | some d => d
      | none   => { fmt := fmt, wellFormed := true, entries := [] }
    match upsertZed baseDoc zedPayload with
    | none => (fs, .failed)
    | some (newDoc, changed) =>
        if !changed then
          (fs, .upToDate)
        else if dryRun then
          (fs, .dryRun)
        else
          match existing with
          | none =>
              if fs.writeOk cfgPath then
                (fs.writeFile cfgPath newDoc, .installed)
              else
                (fs, .failed)
          | some orig =>
              if fs.writeOk bkpPath && fs.verifyOk bkpPath then
                let fsBkp := fs.writeFile bkpPath orig
                if fsBkp.writeOk cfgPath then
                  (fsBkp.writeFile cfgPath newDoc, .installed)
                else
                  (fsBkp, .failed)
              else
                (fs, .failed)

/-- Exact rollback of `cfgPath` from its verified backup at `bkpPath`. -/
def rollbackFromBackup (fs : FsState) (cfgPath bkpPath : Nat) : FsState :=
  match fs.files bkpPath with
  | some orig => fs.writeFile cfgPath orig
  | none      => fs

/-- Theorem 14: `--dry-run` NEVER mutates the filesystem. -/
theorem atomicInstallOne_dryRun_zero_writes
    (fs : FsState) (cfgPath bkpPath : Nat) (fmt : McpConfigFmt) (zedPayload : Nat) :
    (atomicInstallOne fs cfgPath bkpPath fmt zedPayload true).1 = fs := by
  unfold atomicInstallOne
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Theorem 15: Failed backup write or failed backup readback verification blocks `cfgPath`
    replacement completely (`fs' = fs`, outcome `.failed`). -/
theorem atomicInstallOne_backup_fail_blocks_cfg_write
    (fs : FsState) (cfgPath bkpPath : Nat) (fmt : McpConfigFmt) (zedPayload : Nat)
    (orig : ConfigDoc)
    (hfmt : fmt ≠ .unsupportedManual)
    (hread : fs.readOk cfgPath = true)
    (hex : fs.files cfgPath = some orig)
    (hbkpFail : (fs.writeOk bkpPath && fs.verifyOk bkpPath) = false) :
    (atomicInstallOne fs cfgPath bkpPath fmt zedPayload false).1 = fs ∧
    (atomicInstallOne fs cfgPath bkpPath fmt zedPayload false).1.files cfgPath = some orig := by
  unfold atomicInstallOne
  have hbeq : (fmt == .unsupportedManual) = false := beq_false_of_ne hfmt
  simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hread, Bool.not_true, hex]
  cases hup : upsertZed orig zedPayload with
  | none => exact ⟨rfl, hex⟩
  | some pair =>
      rcases pair with ⟨newDoc, changed⟩
      dsimp only
      by_cases hchg : changed = false
      · simp [hchg, hex]
      · have hchgT : changed = true := by
          cases changed
          · exact absurd rfl hchg
          · rfl
        simp [hchgT, hbkpFail, hex]

/-- Theorem 16: Atomic write failure on `cfgPath` leaves `cfgPath` completely untouched
    (even when backup succeeded). -/
theorem atomicInstallOne_write_fail_preserves_cfg
    (fs : FsState) (cfgPath bkpPath : Nat) (fmt : McpConfigFmt) (zedPayload : Nat)
    (hne : cfgPath ≠ bkpPath)
    (hwFail : fs.writeOk cfgPath = false) :
    (atomicInstallOne fs cfgPath bkpPath fmt zedPayload false).1.files cfgPath = fs.files cfgPath := by
  unfold atomicInstallOne
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · simp [hwFail]
            · split
              · simp [FsState.writeFile, hwFail, hne]
              · rfl

/-- Theorem 17: Exact Rollback Preservation — whenever `atomicInstallOne` modifies an existing
    config `orig` (`cfgPath ≠ bkpPath`), the verified backup holds exact `orig`, and
    `rollbackFromBackup` restores `cfgPath` to exact `some orig`! -/
theorem atomicInstallOne_installed_rollback_exact
    (fs fs' : FsState) (cfgPath bkpPath : Nat) (fmt : McpConfigFmt) (zedPayload : Nat)
    (orig : ConfigDoc)
    (hne : cfgPath ≠ bkpPath)
    (hex : fs.files cfgPath = some orig)
    (hres : atomicInstallOne fs cfgPath bkpPath fmt zedPayload false = (fs', .installed)) :
    fs'.files bkpPath = some orig ∧
    (rollbackFromBackup fs' cfgPath bkpPath).files cfgPath = some orig := by
  unfold atomicInstallOne at hres
  by_cases hman : (fmt == .unsupportedManual) = true
  · simp [hman] at hres
  · simp only [hman, Bool.false_eq_true, ↓reduceIte] at hres
    by_cases hread : fs.readOk cfgPath = false
    · simp [hread] at hres
    · have hreadT : fs.readOk cfgPath = true := by
        cases h : fs.readOk cfgPath
        · exact absurd h hread
        · rfl
      simp only [hreadT, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hex] at hres
      cases hup : upsertZed orig zedPayload with
      | none => simp [hup] at hres
      | some pair =>
          rcases pair with ⟨newDoc, changed⟩
          simp only [hup] at hres
          by_cases hchg : changed = false
          · simp [hchg] at hres
          · have hchgT : changed = true := by
              cases changed
              · exact absurd rfl hchg
              · rfl
            simp only [hchgT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
            by_cases hbkp : (fs.writeOk bkpPath && fs.verifyOk bkpPath) = false
            · simp [hbkp] at hres
            · have hbkpT : (fs.writeOk bkpPath && fs.verifyOk bkpPath) = true := by
                cases h : (fs.writeOk bkpPath && fs.verifyOk bkpPath)
                · exact absurd h hbkp
                · rfl
              simp only [hbkpT, ↓reduceIte] at hres
              by_cases hw : (fs.writeFile bkpPath orig).writeOk cfgPath = false
              · simp [hw] at hres
              · have hwT : (fs.writeFile bkpPath orig).writeOk cfgPath = true := by
                  cases h : (fs.writeFile bkpPath orig).writeOk cfgPath
                  · exact absurd h hw
                  · rfl
                simp only [hwT, ↓reduceIte, Prod.mk.injEq] at hres
                rcases hres with ⟨hfs', _⟩
                subst hfs'
                have hneSym : bkpPath ≠ cfgPath := Ne.symm hne
                have hbkpExact :
                    ((fs.writeFile bkpPath orig).writeFile cfgPath newDoc).files bkpPath = some orig := by
                  simp [FsState.writeFile, hneSym]
                refine ⟨hbkpExact, ?_⟩
                unfold rollbackFromBackup
                rw [hbkpExact]
                simp [FsState.writeFile]

/-- Theorem 18: Frame Preservation — `atomicInstallOne` never modifies any path distinct from
    `cfgPath` and `bkpPath`. -/
theorem atomicInstallOne_frame_disjoint
    (fs : FsState) (cfgPath bkpPath p : Nat) (fmt : McpConfigFmt)
    (zedPayload : Nat) (dryRun : Bool)
    (h1 : p ≠ cfgPath) (h2 : p ≠ bkpPath) :
    (atomicInstallOne fs cfgPath bkpPath fmt zedPayload dryRun).1.files p = fs.files p := by
  unfold atomicInstallOne
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · split <;> simp [FsState.writeFile, h1]
            · split
              · split <;> simp [FsState.writeFile, h1, h2]
              · rfl

/-! ## Section 5: End-to-End Interactive TTY Session & Multi-Harness Installer Composition -/

/-- Harness target descriptor binding harness ID, config path, backup path, and schema format. -/
structure HarnessTarget where
  id      : Nat
  cfgPath : Nat
  bkpPath : Nat
  fmt     : McpConfigFmt
  deriving DecidableEq, Repr

/-- Session-level outcome of `zedc mcp install`. -/
inductive SessionOutcome where
  | applied (outcomes : List (Nat × WriteOutcome))
  | cancelled
  | emptySelection
  | rejectedNonTty
  deriving DecidableEq, Repr

/-- Apply `atomicInstallOne` sequentially across selected harness targets. -/
def installTargets (fs : FsState) (targets : List HarnessTarget)
    (zedPayload : Nat) (dryRun : Bool) : FsState × List (Nat × WriteOutcome) :=
  targets.foldl
    (fun (acc : FsState × List (Nat × WriteOutcome)) t =>
      let (fs', out) := atomicInstallOne acc.1 t.cfgPath t.bkpPath t.fmt zedPayload dryRun
      (fs', acc.2 ++ [(t.id, out)]))
    (fs, [])

/-- End-to-end `CODEX M6/M8` installer session model combining TTY gating, interactive
    checkbox selector execution, explicit approval checks, and atomic config writes. -/
def runInstallerSession
    (fs : FsState) (targets : List HarnessTarget) (initSt : CheckboxState)
    (isTty explicitApproval dryRun : Bool) (keyBytes : List Nat) (zedPayload : Nat) :
    FsState × SessionOutcome :=
  if isTty && !explicitApproval && !dryRun then
    let evs := decodeKeyBytes keyBytes
    let finSt := checkboxRun initSt evs
    match finSt.phase with
    | .confirmed =>
        let sel := selectedIds finSt
        if sel.isEmpty then
          (fs, .emptySelection)
        else
          let chosen := targets.filter (fun t => sel.contains t.id)
          let (fs', outs) := installTargets fs chosen zedPayload false
          (fs', .applied outs)
    | _ => (fs, .cancelled)
  else if !isTty && !explicitApproval && !dryRun then
    (fs, .rejectedNonTty)
  else
    let (fs', outs) := installTargets fs targets zedPayload dryRun
    (fs', .applied outs)

private theorem installTargets_frame_disjoint
    (fs : FsState) (targets : List HarnessTarget) (zedPayload : Nat) (dryRun : Bool) (p : Nat)
    (hdisj : ∀ t ∈ targets, p ≠ t.cfgPath ∧ p ≠ t.bkpPath) :
    (installTargets fs targets zedPayload dryRun).1.files p = fs.files p := by
  unfold installTargets
  suffices ∀ (acc : List (Nat × WriteOutcome)) (fs0 : FsState),
      (targets.foldl
        (fun (a : FsState × List (Nat × WriteOutcome)) t =>
          let (fs', out) := atomicInstallOne a.1 t.cfgPath t.bkpPath t.fmt zedPayload dryRun
          (fs', a.2 ++ [(t.id, out)]))
        (fs0, acc)).1.files p = fs0.files p from this [] fs
  induction targets with
  | nil => intro _ _; rfl
  | cons t rest ih =>
      intro acc fs0
      simp only [List.foldl_cons]
      have ht := hdisj t (List.Mem.head rest)
      have hrest : ∀ u ∈ rest, p ≠ u.cfgPath ∧ p ≠ u.bkpPath :=
        fun u hu => hdisj u (List.Mem.tail t hu)
      rw [ih hrest]
      exact atomicInstallOne_frame_disjoint fs0 t.cfgPath t.bkpPath p t.fmt zedPayload dryRun ht.1 ht.2

/-- Theorem 19: Headless bare `zedc mcp install` (`isTty = false`, `explicitApproval = false`,
    `dryRun = false`) ALWAYS fails closed with `.rejectedNonTty` and ZERO filesystem writes. -/
theorem headless_bare_install_fails_closed
    (fs : FsState) (targets : List HarnessTarget) (initSt : CheckboxState)
    (keyBytes : List Nat) (zedPayload : Nat) :
    runInstallerSession fs targets initSt false false false keyBytes zedPayload =
      (fs, .rejectedNonTty) := by
  rfl

/-- Theorem 20: Interactive `Ctrl-C` cancel (or any trace ending in `.cancelled`/`.active`)
    ALWAYS produces `.cancelled` with ZERO filesystem writes. -/
theorem interactive_cancel_zero_writes
    (fs : FsState) (targets : List HarnessTarget) (initSt : CheckboxState)
    (keyBytes : List Nat) (zedPayload : Nat)
    (hnotConf : (checkboxRun initSt (decodeKeyBytes keyBytes)).phase ≠ .confirmed) :
    runInstallerSession fs targets initSt true false false keyBytes zedPayload =
      (fs, .cancelled) := by
  unfold runInstallerSession
  dsimp only
  cases hph : (checkboxRun initSt (decodeKeyBytes keyBytes)).phase with
  | confirmed => exact absurd hph hnotConf
  | active => rfl
  | cancelled => rfl

/-- Theorem 21: Single/subset selection isolation — when an interactive session confirms a
    selection `sel`, any path `p` disjoint from the chosen harnesses' `(cfgPath, bkpPath)`
    pairs is strictly untouched. -/
theorem interactive_confirmed_unselected_untouched
    (fs : FsState) (targets : List HarnessTarget) (initSt : CheckboxState)
    (keyBytes : List Nat) (zedPayload p : Nat)
    (hdisj : ∀ t ∈ targets,
      (selectedIds (checkboxRun initSt (decodeKeyBytes keyBytes))).contains t.id = true →
      p ≠ t.cfgPath ∧ p ≠ t.bkpPath) :
    (runInstallerSession fs targets initSt true false false keyBytes zedPayload).1.files p =
      fs.files p := by
  unfold runInstallerSession
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
  cases hph : (checkboxRun initSt (decodeKeyBytes keyBytes)).phase with
  | active => rfl
  | cancelled => rfl
  | confirmed =>
      dsimp only
      split
      · rfl
      · apply installTargets_frame_disjoint
        intro t ht
        have hmem := List.mem_filter.mp ht
        exact hdisj t hmem.1 hmem.2

/-! ## Section 6: Concrete Executable Witnesses & Fail-Closed Negative Controls -/

/-- Sample harness targets: Claude Code (JSON, id=1, cfg=10, bkp=11),
    Claude Desktop (JSON, id=2, cfg=20, bkp=21), Codex CLI (TOML, id=3, cfg=30, bkp=31). -/
def targetClaudeCode : HarnessTarget := { id := 1, cfgPath := 10, bkpPath := 11, fmt := .jsonClaudeCode }
def targetClaudeDesk : HarnessTarget := { id := 2, cfgPath := 20, bkpPath := 21, fmt := .jsonMcpServers }
def targetCodexToml  : HarnessTarget := { id := 3, cfgPath := 30, bkpPath := 31, fmt := .tomlCodex }

def docClaudeCode0 : ConfigDoc :=
  { fmt := .jsonClaudeCode, wellFormed := true, entries := [{ key := 100, payload := 777 }] }
def docClaudeDesk0 : ConfigDoc :=
  { fmt := .jsonMcpServers, wellFormed := true, entries := [{ key := 200, payload := 888 }] }
def docCodexToml0 : ConfigDoc :=
  { fmt := .tomlCodex, wellFormed := true, entries := [{ key := 300, payload := 999 }] }

def sampleFs : FsState :=
  { files := fun p =>
      if p == 10 then some docClaudeCode0
      else if p == 20 then some docClaudeDesk0
      else if p == 30 then some docCodexToml0
      else none
    readOk   := fun _ => true
    writeOk  := fun _ => true
    verifyOk := fun _ => true }

def sampleInitSt : CheckboxState :=
  checkboxInit
    [ { id := 1, detected := true, configured := false, checked := true },
      { id := 2, detected := true, configured := false, checked := true } ]
    24

/-- Positive Witness 1 (M8 Interactive Single-Select):
    `Down` (`[27,91,66]`) -> `Space` (`[32]`, unchecks Claude Desktop) -> `Enter` (`[13]`)
    installs ONLY Claude Code, preserves Claude Code's existing key `100`, writes verified
    backup at path `11`, and leaves Claude Desktop (path `20`) completely untouched. -/
theorem witness_pos1_m8_down_space_enter_single_select :
    let (fs', out) := runInstallerSession sampleFs [targetClaudeCode, targetClaudeDesk]
      sampleInitSt true false false [27, 91, 66, 32, 13] 42
    out = .applied [(1, .installed)] ∧
    (fs'.files 10).bind (fun d => docLookup d ZED_KEY) = some 42 ∧
    (fs'.files 10).bind (fun d => docLookup d 100) = some 777 ∧
    fs'.files 11 = some docClaudeCode0 ∧
    fs'.files 20 = some docClaudeDesk0 ∧
    fs'.files 21 = none := by
  decide

/-- Positive Witness 2 (M6 Codex TOML Atomic Install + Exact Rollback):
    Installing onto `tomlCodex` preserves user key `300`, installs `ZED_KEY := 55`,
    and `rollbackFromBackup` restores exact `docCodexToml0`. -/
theorem witness_pos2_m6_codex_toml_install_and_rollback :
    let (fs', out) := atomicInstallOne sampleFs 30 31 .tomlCodex 55 false
    out = .installed ∧
    (fs'.files 30).bind (fun d => docLookup d ZED_KEY) = some 55 ∧
    (fs'.files 30).bind (fun d => docLookup d 300) = some 999 ∧
    fs'.files 31 = some docCodexToml0 ∧
    (rollbackFromBackup fs' 30 31).files 30 = some docCodexToml0 := by
  decide

/-- Unguarded buggy headless installer omitting the non-TTY approval gate (negative control 1). -/
def buggyHeadlessInstall (fs : FsState) (targets : List HarnessTarget) (zedPayload : Nat) : FsState :=
  (installTargets fs targets zedPayload false).1

/-- Negative Control 1: Headless bare install MUST fail closed with zero writes;
    an unguarded installer that skips the non-TTY approval gate silently mutates `cfgPath 10`. -/
theorem control_neg1_headless_without_gate_mutates_disk :
    runInstallerSession sampleFs [targetClaudeCode] sampleInitSt false false false [] 42 =
      (sampleFs, .rejectedNonTty) ∧
    (buggyHeadlessInstall sampleFs [targetClaudeCode] 42).files 10 ≠ sampleFs.files 10 :=
  ⟨rfl, by decide⟩

/-- Filesystem where backup readback verification fails (`verifyOk 11 = false`). -/
def corruptBackupFs : FsState :=
  { sampleFs with verifyOk := fun p => p != 11 }

/-- Unguarded buggy installer that skips backup readback verification (negative control 2). -/
def buggyInstallSkipVerify (fs : FsState) (cfgPath : Nat) (zedPayload : Nat) : FsState :=
  match fs.files cfgPath with
  | some orig =>
      match upsertZed orig zedPayload with
      | some (newDoc, true) => fs.writeFile cfgPath newDoc
      | _ => fs
  | none => fs

/-- Negative Control 2: When backup readback verification fails, `atomicInstallOne` fails closed
    and preserves `cfgPath 10` untouched, whereas an unguarded writer overwrites `cfgPath 10`
    leaving NO verified backup at path `11` for rollback. -/
theorem control_neg2_corrupt_backup_blocks_write_vs_unguarded :
    let (fsSafe, outSafe) := atomicInstallOne corruptBackupFs 10 11 .jsonClaudeCode 42 false
    let fsBuggy := buggyInstallSkipVerify corruptBackupFs 10 42
    outSafe = .failed ∧
    fsSafe.files 10 = some docClaudeCode0 ∧
    fsBuggy.files 10 ≠ some docClaudeCode0 ∧
    fsBuggy.files 11 = none := by
  decide

/-- Corrupt/malformed TOML config (`wellFormed = false`) with existing user entry `300`. -/
def corruptTomlDoc : ConfigDoc :=
  { fmt := .tomlCodex, wellFormed := false, entries := [{ key := 300, payload := 999 }] }

def corruptSchemaFs : FsState :=
  { sampleFs with files := fun p => if p == 30 then some corruptTomlDoc else sampleFs.files p }

/-- Unguarded clobbering writer that overwrites malformed configs from scratch (negative control 3). -/
def buggyClobberWriter (fs : FsState) (cfgPath : Nat) (fmt : McpConfigFmt) (zedPayload : Nat) : FsState :=
  fs.writeFile cfgPath { fmt := fmt, wellFormed := true, entries := [{ key := ZED_KEY, payload := zedPayload }] }

/-- Negative Control 3: Malformed schema fails closed under `atomicInstallOne` (preserving user
    entry `300`), whereas an unguarded clobbering writer destroys user entry `300`. -/
theorem control_neg3_corrupt_schema_clobber_prevented :
    let (fsSafe, outSafe) := atomicInstallOne corruptSchemaFs 30 31 .tomlCodex 42 false
    let fsBuggy := buggyClobberWriter corruptSchemaFs 30 .tomlCodex 42
    outSafe = .failed ∧
    (fsSafe.files 30).bind (fun d => docLookup d 300) = some 999 ∧
    (fsBuggy.files 30).bind (fun d => docLookup d 300) = none := by
  decide

/-- Unguarded checkbox step without terminal-phase absorption (negative control 4). -/
def buggyCheckboxStepNoAbsorb (st : CheckboxState) : KeyEvent → CheckboxState
  | .enter  => { st with phase := .confirmed }
  | .cancel => { st with phase := .cancelled }
  | _       => st

/-- Negative Control 4: A trailing `Enter` byte after `Ctrl-C` (`[3, 13]`) is strictly absorbed
    by `checkboxRun` (remaining `.cancelled` with zero writes), whereas an unguarded state machine
    without terminal-phase absorption resurrects `.confirmed`! -/
theorem control_neg4_post_cancel_enter_absorbed_vs_buggy_resurrection :
    let evs := decodeKeyBytes [3, 13]
    (checkboxRun sampleInitSt evs).phase = .cancelled ∧
    (evs.foldl buggyCheckboxStepNoAbsorb sampleInitSt).phase = .confirmed ∧
    (checkboxRun sampleInitSt evs).phase ≠ (evs.foldl buggyCheckboxStepNoAbsorb sampleInitSt).phase := by
  decide

end ZedVerify.CodexM6M8McpInstallerTtySelectorSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.decodeKeyBytes_canonical_sequences' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.decodeKeyBytes_canonical_sequences

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxInit_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxInit_wf

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxStep_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxStep_preserves_wf

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxRun_preserves_wf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxRun_preserves_wf

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxRun_terminal_absorbing' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxRun_terminal_absorbing

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxStep_space_involutive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxStep_space_involutive

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxStep_down_up_cursor_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.checkboxStep_down_up_cursor_inverse

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.upsertZed_non_clobbering_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.upsertZed_non_clobbering_sound

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.upsertZed_idempotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.upsertZed_idempotent

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.removeZed_non_clobbering_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.removeZed_non_clobbering_sound

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.atomicInstallOne_installed_rollback_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.atomicInstallOne_installed_rollback_exact

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.atomicInstallOne_frame_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.atomicInstallOne_frame_disjoint

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.headless_bare_install_fails_closed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.headless_bare_install_fails_closed

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.interactive_cancel_zero_writes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.interactive_cancel_zero_writes

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.interactive_confirmed_unselected_untouched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.interactive_confirmed_unselected_untouched

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg1_headless_without_gate_mutates_disk' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg1_headless_without_gate_mutates_disk

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg2_corrupt_backup_blocks_write_vs_unguarded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg2_corrupt_backup_blocks_write_vs_unguarded

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg3_corrupt_schema_clobber_prevented' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg3_corrupt_schema_clobber_prevented

/-- info: 'ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg4_post_cancel_enter_absorbed_vs_buggy_resurrection' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CodexM6M8McpInstallerTtySelectorSound.control_neg4_post_cancel_enter_absorbed_vs_buggy_resurrection
