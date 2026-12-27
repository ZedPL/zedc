/-!
# W103_ZabiVersionCompat

Self-contained, stdlib-only Lean 4 formalization of the `ZABI v1` `(major, minor)`
host/plugin compatibility predicate:

  `compat host plugin := host.major = plugin.major ∧ plugin.minor ≤ host.minor`

Core kernel-checked theorems:
1. Algebraic partial-order laws: reflexivity (`compat_refl`), transitivity
   (`compat_trans`), antisymmetry (`compat_antisymm`), and strict minor-upgrade
   asymmetry (`compat_not_symm`, `compat_strict_minor_asymm`).
2. Major-version skew rejection: `reject_major_skew`, `reject_major_lt`,
   `reject_major_gt`, `reject_major_bump_right`, `reject_major_bump_left`, and
   `reject_minor_too_new`.
3. Fail-closed structured handshake verdict (`checkCompat`) with exact soundness
   and completeness equivalences against `compat`, major skew, and minor skew.
4. `ZABI v1` monotonicity, closure, and multi-plugin manifest negotiation,
   including existence and minimality of the least compatible ZABI v1 host.
5. Wire-level `UInt16` `(major, minor)` compatibility equivalence and 32-bit
   packed header roundtrip (`packWire` / `unpackWire`).
6. Concrete test vectors and negative-control theorems proving both conjuncts
   of `compat` are indispensable.
-/

namespace W103.ZabiVersionCompat

/-! ## 1. Version Representation and ZABI v1 Constants -/

/-- A ZABI `(major, minor)` semantic version pair. -/
structure ZabiVersion where
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

/-- Canonical ZABI v1 major version number (`1`). -/
def zabiV1Major : Nat := 1

/-- Baseline ZABI v1.0 version (`major = 1, minor = 0`). -/
def zabiV1Base : ZabiVersion := { major := zabiV1Major, minor := 0 }

/-- Predicate characterizing versions in the ZABI v1 major line. -/
def isZabiV1 (v : ZabiVersion) : Prop :=
  v.major = zabiV1Major

/-- Executable check for ZABI v1 membership. -/
def isZabiV1Bool (v : ZabiVersion) : Bool :=
  v.major == zabiV1Major

theorem isZabiV1Bool_eq_true_iff (v : ZabiVersion) :
    isZabiV1Bool v = true ↔ isZabiV1 v := by
  simp [isZabiV1Bool, isZabiV1]

/-! ## 2. Compatibility Predicate and Executable Decision Procedure -/

/-- A host is ZABI-compatible with a plugin iff they share the same major
    version and the host's minor version is at least the plugin's minor version. -/
def compat (host plugin : ZabiVersion) : Prop :=
  host.major = plugin.major ∧ plugin.minor ≤ host.minor

instance (host plugin : ZabiVersion) : Decidable (compat host plugin) :=
  inferInstanceAs (Decidable (host.major = plugin.major ∧ plugin.minor ≤ host.minor))

/-- Boolean decision procedure matching `compat`. -/
def compatBool (host plugin : ZabiVersion) : Bool :=
  (host.major == plugin.major) && decide (plugin.minor ≤ host.minor)

theorem compatBool_eq_true_iff (host plugin : ZabiVersion) :
    compatBool host plugin = true ↔ compat host plugin := by
  simp [compatBool, compat]

theorem compatBool_eq_false_iff (host plugin : ZabiVersion) :
    compatBool host plugin = false ↔ ¬ compat host plugin := by
  rw [← Bool.not_eq_true, compatBool_eq_true_iff]

/-! ## 3. Core Partial-Order Laws: Reflexivity, Transitivity, Antisymmetry -/

/-- Every ZABI version is compatible with itself. -/
theorem compat_refl (v : ZabiVersion) : compat v v :=
  ⟨rfl, Nat.le_refl v.minor⟩

/-- Compatibility is transitive: if `h` supports `m` and `m` supports `p`,
    then `h` supports `p`. -/
theorem compat_trans {h m p : ZabiVersion}
    (hhm : compat h m) (hmp : compat m p) : compat h p :=
  ⟨Eq.trans hhm.1 hmp.1, Nat.le_trans hmp.2 hhm.2⟩

/-- Compatibility is antisymmetric: mutually compatible versions are identical. -/
theorem compat_antisymm {a b : ZabiVersion}
    (hab : compat a b) (hba : compat b a) : a = b := by
  cases a with
  | mk amaj amin =>
    cases b with
    | mk bmaj bmin =>
      have hmaj : amaj = bmaj := hab.1
      have hmin : amin = bmin := Nat.le_antisymm hba.2 hab.2
      subst hmaj
      subst hmin
      rfl

/-- Strict minor upgrade is asymmetric: a newer host accepts an older plugin,
    but the older host rejects the newer plugin. -/
theorem compat_strict_minor_asymm {host plugin : ZabiVersion}
    (hmaj : host.major = plugin.major) (hmin : plugin.minor < host.minor) :
    compat host plugin ∧ ¬ compat plugin host := by
  refine ⟨⟨hmaj, Nat.le_of_lt hmin⟩, ?_⟩
  intro hrev
  exact Nat.not_le_of_gt hmin hrev.2

/-- Compatibility is not symmetric in general. -/
theorem compat_not_symm : ∃ host plugin : ZabiVersion,
    compat host plugin ∧ ¬ compat plugin host :=
  ⟨{ major := 1, minor := 1 }, { major := 1, minor := 0 },
    compat_strict_minor_asymm rfl (Nat.zero_lt_one)⟩

/-! ## 4. Rejection of Major-Version Skew and Minor Forward Skew -/

theorem compat_implies_same_major {host plugin : ZabiVersion}
    (h : compat host plugin) : host.major = plugin.major :=
  h.1

theorem compat_implies_minor_le {host plugin : ZabiVersion}
    (h : compat host plugin) : plugin.minor ≤ host.minor :=
  h.2

/-- Any major-version mismatch is unconditionally rejected, regardless of minor versions. -/
theorem reject_major_skew {host plugin : ZabiVersion}
    (hne : host.major ≠ plugin.major) : ¬ compat host plugin := by
  intro hc
  exact hne hc.1

/-- Strict major-version underflow (`host.major < plugin.major`) is rejected. -/
theorem reject_major_lt {host plugin : ZabiVersion}
    (hlt : host.major < plugin.major) : ¬ compat host plugin :=
  reject_major_skew (Nat.ne_of_lt hlt)

/-- Strict major-version overflow (`plugin.major < host.major`) is rejected. -/
theorem reject_major_gt {host plugin : ZabiVersion}
    (hgt : plugin.major < host.major) : ¬ compat host plugin :=
  reject_major_skew (Nat.ne_of_gt hgt)

/-- Bumping a plugin's major version by any positive offset breaks compatibility. -/
theorem reject_major_bump_right (v : ZabiVersion) (k : Nat) (hk : 0 < k)
    (pluginMinor : Nat) :
    ¬ compat v { major := v.major + k, minor := pluginMinor } := by
  apply reject_major_lt
  exact Nat.lt_add_of_pos_right hk

/-- Bumping a host's major version by any positive offset breaks backward compatibility. -/
theorem reject_major_bump_left (v : ZabiVersion) (k : Nat) (hk : 0 < k)
    (hostMinor : Nat) :
    ¬ compat { major := v.major + k, minor := hostMinor } v := by
  apply reject_major_gt
  exact Nat.lt_add_of_pos_right hk

/-- A plugin requiring a strictly newer minor version than the host is rejected. -/
theorem reject_minor_too_new {host plugin : ZabiVersion}
    (hlt : host.minor < plugin.minor) : ¬ compat host plugin := by
  intro hc
  exact Nat.not_le_of_gt hlt hc.2

/-! ## 5. Structured Fail-Closed Handshake Verdict -/

/-- Structured ZABI handshake outcome distinguishing major skew from minor skew. -/
inductive CompatVerdict where
  | accepted
  | rejectedMajorSkew (hostMajor pluginMajor : Nat)
  | rejectedMinorTooNew (hostMinor pluginMinor : Nat)
  deriving DecidableEq, Repr

/-- Deterministic fail-closed ZABI version handshake checker. -/
def checkCompat (host plugin : ZabiVersion) : CompatVerdict :=
  if host.major ≠ plugin.major then
    .rejectedMajorSkew host.major plugin.major
  else if host.minor < plugin.minor then
    .rejectedMinorTooNew host.minor plugin.minor
  else
    .accepted

theorem checkCompat_accepted_iff (host plugin : ZabiVersion) :
    checkCompat host plugin = .accepted ↔ compat host plugin := by
  unfold checkCompat compat
  by_cases hmaj : host.major = plugin.major
  · simp only [hmaj, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    by_cases hmin : host.minor < plugin.minor
    · simp only [hmin, ↓reduceIte, reduceCtorEq, false_iff]
      exact Nat.not_le_of_gt hmin
    · simp only [hmin, ↓reduceIte, true_iff]
      exact Nat.le_of_not_lt hmin
  · simp [hmaj]

theorem checkCompat_major_skew_iff (host plugin : ZabiVersion) :
    checkCompat host plugin = .rejectedMajorSkew host.major plugin.major ↔
      host.major ≠ plugin.major := by
  unfold checkCompat
  by_cases hmaj : host.major = plugin.major
  · simp only [hmaj, ne_eq, not_true_eq_false, ↓reduceIte, iff_false]
    split <;> simp
  · simp [hmaj]

theorem checkCompat_minor_too_new_iff (host plugin : ZabiVersion) :
    checkCompat host plugin = .rejectedMinorTooNew host.minor plugin.minor ↔
      host.major = plugin.major ∧ host.minor < plugin.minor := by
  unfold checkCompat
  by_cases hmaj : host.major = plugin.major
  · simp only [hmaj, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
    by_cases hmin : host.minor < plugin.minor
    · simp [hmin]
    · simp [hmin]
  · simp [hmaj]

/-- Fail-closed guarantee: any incompatible pair yields a non-accepted verdict. -/
theorem checkCompat_fail_closed {host plugin : ZabiVersion}
    (hnot : ¬ compat host plugin) : checkCompat host plugin ≠ .accepted := by
  intro hacc
  exact hnot ((checkCompat_accepted_iff host plugin).mp hacc)

/-! ## 6. ZABI v1 Monotonicity, Closure, and Upgrade Safety -/

/-- Advance a version's minor number by `delta` while preserving its major line. -/
def upgradeMinor (v : ZabiVersion) (delta : Nat) : ZabiVersion :=
  { major := v.major, minor := v.minor + delta }

theorem upgradeMinor_compat_self (v : ZabiVersion) (delta : Nat) :
    compat (upgradeMinor v delta) v :=
  ⟨rfl, Nat.le_add_right v.minor delta⟩

/-- Upgrading a host's minor version preserves compatibility with all previously
    compatible plugins. -/
theorem compat_host_minor_upgrade {host plugin : ZabiVersion} (delta : Nat)
    (hc : compat host plugin) : compat (upgradeMinor host delta) plugin :=
  compat_trans (upgradeMinor_compat_self host delta) hc

/-- Every ZABI v1 host accepts the baseline ZABI 1.0 plugin. -/
theorem compat_v1_base_bottom {host : ZabiVersion} (hv1 : isZabiV1 host) :
    compat host zabiV1Base :=
  ⟨hv1, Nat.zero_le host.minor⟩

/-- ZABI v1 hosts are closed under compatibility: any accepted plugin is also ZABI v1. -/
theorem compat_v1_closed {host plugin : ZabiVersion}
    (hv1 : isZabiV1 host) (hc : compat host plugin) : isZabiV1 plugin :=
  Eq.trans hc.1.symm hv1

/-- A ZABI v1 host rejects any ZABI v0 plugin. -/
theorem compat_rejects_v0_plugin {host plugin : ZabiVersion}
    (hv1 : isZabiV1 host) (hv0 : plugin.major = 0) : ¬ compat host plugin := by
  apply reject_major_skew
  rw [hv1, hv0]
  decide

/-- A ZABI v1 host rejects any ZABI v2 plugin. -/
theorem compat_rejects_v2_plugin {host plugin : ZabiVersion}
    (hv1 : isZabiV1 host) (hv2 : plugin.major = 2) : ¬ compat host plugin := by
  apply reject_major_skew
  rw [hv1, hv2]
  decide

/-! ## 7. Multi-Plugin Manifest Negotiation and Least Compatible ZABI v1 Host -/

/-- A host is manifest-compatible with a plugin list iff it is compatible with every plugin. -/
def allCompat (host : ZabiVersion) (plugins : List ZabiVersion) : Prop :=
  ∀ p ∈ plugins, compat host p

theorem allCompat_nil (host : ZabiVersion) : allCompat host [] := by
  intro p hp
  cases hp

theorem allCompat_cons (host p : ZabiVersion) (ps : List ZabiVersion) :
    allCompat host (p :: ps) ↔ compat host p ∧ allCompat host ps := by
  constructor
  · intro hall
    exact ⟨hall p (List.mem_cons_self), fun q hq => hall q (List.mem_cons_of_mem p hq)⟩
  · rintro ⟨hp, hps⟩ q hq
    cases hq with
    | head => exact hp
    | tail _ hmem => exact hps q hmem

/-- Transitivity lifts to plugin manifests: any host supporting `host` also supports
    every manifest supported by `host`. -/
theorem allCompat_host_upgrade {host' host : ZabiVersion} {plugins : List ZabiVersion}
    (hup : compat host' host) (hall : allCompat host plugins) :
    allCompat host' plugins :=
  fun p hp => compat_trans hup (hall p hp)

/-- Maximum minor version required across a plugin list (0 for empty list). -/
def maxMinor : List ZabiVersion → Nat
  | [] => 0
  | p :: ps => Nat.max p.minor (maxMinor ps)

theorem le_maxMinor_of_mem {p : ZabiVersion} {ps : List ZabiVersion}
    (hmem : p ∈ ps) : p.minor ≤ maxMinor ps := by
  induction ps with
  | nil => cases hmem
  | cons q qs ih =>
    cases hmem with
    | head => exact Nat.le_max_left p.minor (maxMinor qs)
    | tail _ htail => exact Nat.le_trans (ih htail) (Nat.le_max_right q.minor (maxMinor qs))

theorem maxMinor_le_of_all {m : Nat} {ps : List ZabiVersion}
    (hall : ∀ p ∈ ps, p.minor ≤ m) : maxMinor ps ≤ m := by
  induction ps with
  | nil => exact Nat.zero_le m
  | cons q qs ih =>
    simp only [maxMinor]
    exact Nat.max_le.mpr
      ⟨hall q List.mem_cons_self, ih (fun p hp => hall p (List.mem_cons_of_mem q hp))⟩

/-- Minimum ZABI v1 host version capable of loading every plugin in `plugins`. -/
def minHostForV1 (plugins : List ZabiVersion) : ZabiVersion :=
  { major := zabiV1Major, minor := maxMinor plugins }

theorem minHostForV1_is_v1 (plugins : List ZabiVersion) :
    isZabiV1 (minHostForV1 plugins) :=
  rfl

/-- `minHostForV1` is compatible with every plugin when all plugins are ZABI v1. -/
theorem minHostForV1_sound {plugins : List ZabiVersion}
    (hv1 : ∀ p ∈ plugins, isZabiV1 p) :
    allCompat (minHostForV1 plugins) plugins := by
  intro p hp
  exact ⟨(hv1 p hp).symm, le_maxMinor_of_mem hp⟩

/-- `minHostForV1` is the least ZABI v1 host compatible with `plugins`. -/
theorem minHostForV1_minimal {host : ZabiVersion} {plugins : List ZabiVersion}
    (hv1 : isZabiV1 host) (hall : allCompat host plugins) :
    compat host (minHostForV1 plugins) := by
  refine ⟨hv1, ?_⟩
  exact maxMinor_le_of_all (fun p hp => (hall p hp).2)

/-! ## 8. Wire-Level `UInt16` Compatibility and Packed `UInt32` Roundtrip -/

/-- On-the-wire ZABI v1 header version fields (`abi_major : u16`, `abi_minor : u16`). -/
structure WireZabiVersion where
  major : UInt16
  minor : UInt16
  deriving DecidableEq, Repr

/-- Lift a wire version to its mathematical `Nat` pair. -/
def WireZabiVersion.toZabiVersion (w : WireZabiVersion) : ZabiVersion :=
  { major := w.major.toNat, minor := w.minor.toNat }

/-- Executable wire-level compatibility predicate over `UInt16`. -/
def wireCompat (host plugin : WireZabiVersion) : Bool :=
  (host.major == plugin.major) && (plugin.minor ≤ host.minor)

private theorem uint16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      exact congrArg UInt16.ofBitVec (BitVec.eq_of_toNat_eq h)

theorem wireCompat_iff_compat (host plugin : WireZabiVersion) :
    wireCompat host plugin = true ↔ compat host.toZabiVersion plugin.toZabiVersion := by
  simp only [wireCompat, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, compat,
    WireZabiVersion.toZabiVersion]
  constructor
  · rintro ⟨hmaj, hmin⟩
    exact ⟨congrArg UInt16.toNat hmaj, hmin⟩
  · rintro ⟨hmaj, hmin⟩
    exact ⟨uint16_eq_of_toNat_eq hmaj, hmin⟩

/-- Pack `(major, minor)` into a 32-bit wire word `major * 2^16 + minor`. -/
def packWire (w : WireZabiVersion) : UInt32 :=
  UInt32.ofNat (w.major.toNat * 65536 + w.minor.toNat)

/-- Unpack a 32-bit wire word back into `(major, minor)`. -/
def unpackWire (word : UInt32) : WireZabiVersion :=
  { major := UInt16.ofNat (word.toNat / 65536)
    minor := UInt16.ofNat (word.toNat % 65536) }

theorem unpackWire_packWire (w : WireZabiVersion) :
    unpackWire (packWire w) = w := by
  cases w with
  | mk maj min =>
    have hmaj : maj.toNat < 65536 := maj.toNat_lt
    have hmin : min.toNat < 65536 := min.toNat_lt
    have hbound : maj.toNat * 65536 + min.toNat < 4294967296 := by omega
    have hpack : (packWire { major := maj, minor := min }).toNat =
        maj.toNat * 65536 + min.toNat := by
      simp [packWire, Nat.mod_eq_of_lt hbound]
    simp only [unpackWire, hpack]
    congr 1
    · apply uint16_eq_of_toNat_eq
      have hdiv : (maj.toNat * 65536 + min.toNat) / 65536 = maj.toNat := by omega
      rw [hdiv]
      simp
    · apply uint16_eq_of_toNat_eq
      have hmod : (maj.toNat * 65536 + min.toNat) % 65536 = min.toNat := by omega
      rw [hmod]
      simp

/-! ## 9. Concrete Test Vectors and Negative-Control Theorems -/

theorem tv_v1_exact : compat { major := 1, minor := 0 } { major := 1, minor := 0 } := by
  decide

theorem tv_v1_host_newer_minor :
    compat { major := 1, minor := 4 } { major := 1, minor := 2 } := by
  decide

theorem tv_v1_reject_plugin_newer_minor :
    ¬ compat { major := 1, minor := 2 } { major := 1, minor := 3 } := by
  decide

theorem tv_reject_v1_v2_major_skew :
    ¬ compat { major := 1, minor := 9 } { major := 2, minor := 0 } := by
  decide

theorem tv_reject_v2_v1_major_skew :
    ¬ compat { major := 2, minor := 9 } { major := 1, minor := 0 } := by
  decide

/-- Negative control 1: checking only `plugin.minor ≤ host.minor` unsoundly accepts
    major-version skew between ZABI v2 host and ZABI v1 plugin. -/
theorem neg_control_missing_major_check :
    let host : ZabiVersion := { major := 2, minor := 5 }
    let plugin : ZabiVersion := { major := 1, minor := 0 }
    plugin.minor ≤ host.minor ∧ ¬ compat host plugin := by
  decide

/-- Negative control 2: checking only `host.major = plugin.major` unsoundly accepts
    a plugin requiring a newer minor ABI than the host provides. -/
theorem neg_control_missing_minor_check :
    let host : ZabiVersion := { major := 1, minor := 0 }
    let plugin : ZabiVersion := { major := 1, minor := 1 }
    host.major = plugin.major ∧ ¬ compat host plugin := by
  decide

end W103.ZabiVersionCompat
