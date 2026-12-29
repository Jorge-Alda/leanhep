/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream

/-!
# T002-01: Threshold quantifier characterization and witness dependence in `YM.Massive.Goal`

Treats `YM.Massive.Goal` strictly as an explicit hypothesis (without proving or
asserting it) and characterizes what follows from its threshold quantifier structure
`∀ ε : ℝ, 0 < ε → ∀ᶠ β in Filter.atTop, YM.Massive.TheoryAt β ε`:

1. **Finite sets vs. the positive half-line:** For every abstract predicate
   `P : ℝ → ℝ → Prop`, `PointwiseEventually P` is strictly equivalent to having a
   single shared coupling threshold `β₀` across every finite set `S : Finset ℝ` of
   positive tolerances (`FinsetSharedEventually P`), and `β₀` may be chosen at least
   any prescribed lower bound `c : ℝ` (`β₀ ≥ c`). By contrast, `UniformEventually P`
   (a single threshold over the whole positive half-line `(0, ∞)`) always implies
   `PointwiseEventually P`, whereas the converse fails in general across predicates
   `P` (witnessed by `counterexampleHalfLine`)—and for every infinite subset
   `E : Set ℝ` (and explicitly for the compact interval `[1, 2]` via
   `counterexampleCompact`), there exists a predicate `P` satisfying
   `PointwiseEventually P` with no shared threshold across `E`.
2. **Witness dependence:** In `YM.Massive.Goal`, all ten existential witnesses of
   `YM.Massive.TheoryAt β ε` (`Sequence`, `Calibration`, `Fields`, `MassFields`,
   `Signals`, `Bases`, `Momentum`, `Fields.Kernel`, `Vacua`, `Continuation`) sit
   inside the scope of both `∀ ε > 0` and `∀ᶠ β in atTop` (and inside
   `YM.Massive.TheoryAt βRef ε` they sit inside the scope of `βRef` and `ε`). From
   the quantifiers alone, thresholds `β₀` may depend on `ε` (or on a finite set `S`),
   and all ten witnesses may depend on both `β` and `ε`; abstract counterexamples
   show that neither `β`-independence nor `ε`-independence of witnesses follows from
   the quantifiers alone.

- **Upstream Package:** `yang-mills-group/OpenAI-QCD-20261104`
  (`53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`, `proof/YM/Massive/Target/Statement.lean`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_01

open Filter
open YM.Massive

/-! ## 1. Abstract threshold quantifiers on `P : ℝ → ℝ → Prop` -/

/-- Pointwise-in-tolerance eventual holding: the exact quantifier pattern of
`YM.Massive.Goal` abstracted to an arbitrary predicate `P : ℝ → ℝ → Prop`. -/
def PointwiseEventually (P : ℝ → ℝ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop, P β ε

/-- Uniform-in-tolerance eventual holding over the entire positive half-line `(0, ∞)`. -/
def UniformEventually (P : ℝ → ℝ → Prop) : Prop :=
  ∀ᶠ β in atTop, ∀ ε : ℝ, 0 < ε → P β ε

/-- Shared-threshold eventual holding across every finite set of positive tolerances. -/
def FinsetSharedEventually (P : ℝ → ℝ → Prop) : Prop :=
  ∀ S : Finset ℝ, (∀ ε ∈ S, 0 < ε) → ∀ᶠ β in atTop, ∀ ε ∈ S, P β ε

/-- Explicit threshold formulation of `PointwiseEventually P`: for each `ε > 0`,
there exists an `ε`-dependent threshold `β₀ : ℝ`. -/
theorem pointwiseEventually_iff_exists_threshold (P : ℝ → ℝ → Prop) :
    PointwiseEventually P ↔ ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → P β ε := by
  simp only [PointwiseEventually, Filter.eventually_atTop]

/-- Explicit threshold formulation of `UniformEventually P`: a single threshold `β₀ : ℝ`
independent of `ε > 0`. -/
theorem uniformEventually_iff_exists_threshold (P : ℝ → ℝ → Prop) :
    UniformEventually P ↔ ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ ε : ℝ, 0 < ε → P β ε := by
  simp only [UniformEventually, Filter.eventually_atTop]

/-- Explicit threshold formulation of `FinsetSharedEventually P`: for every finite set
`S` of positive tolerances, there exists a single shared threshold `β₀ : ℝ`. -/
theorem finsetSharedEventually_iff_exists_threshold (P : ℝ → ℝ → Prop) :
    FinsetSharedEventually P ↔
      ∀ S : Finset ℝ, (∀ ε ∈ S, 0 < ε) → ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ ε ∈ S, P β ε := by
  simp only [FinsetSharedEventually, Filter.eventually_atTop]

/-- Exact characterization for finite sets of positive tolerances: `PointwiseEventually P`
holds if and only if every finite set of positive tolerances admits a shared threshold. -/
theorem pointwiseEventually_iff_finsetShared (P : ℝ → ℝ → Prop) :
    PointwiseEventually P ↔ FinsetSharedEventually P := by
  constructor
  · intro hP S hS
    induction S using Finset.cons_induction with
    | empty =>
      exact Filter.Eventually.of_forall fun _ _ hmem => (Finset.notMem_empty _ hmem).elim
    | cons a s ha ih =>
      have ha_pos : 0 < a := hS a (Finset.mem_cons_self a s)
      have hs_pos : ∀ ε ∈ s, 0 < ε := fun ε hε => hS ε (Finset.mem_cons_of_mem hε)
      filter_upwards [hP a ha_pos, ih hs_pos] with β hβa hβs ε hε
      rcases Finset.mem_cons.mp hε with rfl | hεs
      · exact hβa
      · exact hβs ε hεs
  · intro hFin ε hε
    have hS : ∀ x ∈ ({ε} : Finset ℝ), 0 < x := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact hε
    filter_upwards [hFin {ε} hS] with β hβ
    exact hβ ε (Finset.mem_singleton_self ε)

/-- Given `PointwiseEventually P`, any finite set `S` of positive tolerances, and any
lower bound `c : ℝ`, there exists a shared threshold `β₀ ≥ c` across `S`. -/
theorem pointwiseEventually_finset_exists_threshold_ge {P : ℝ → ℝ → Prop}
    (hP : PointwiseEventually P) (S : Finset ℝ) (hS : ∀ ε ∈ S, 0 < ε) (c : ℝ) :
    ∃ β₀ : ℝ, c ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ ε ∈ S, P β ε := by
  rcases Filter.eventually_atTop.mp ((pointwiseEventually_iff_finsetShared P).mp hP S hS) with
    ⟨β₁, hβ₁⟩
  refine ⟨max β₁ c, le_max_right β₁ c, fun β hβ ε hε => ?_⟩
  exact hβ₁ β (le_trans (le_max_left β₁ c) hβ) ε hε

/-- A uniform threshold over `(0, ∞)` always implies `PointwiseEventually P`. -/
theorem uniformEventually_imp_pointwise {P : ℝ → ℝ → Prop}
    (hU : UniformEventually P) : PointwiseEventually P := by
  intro ε hε
  filter_upwards [hU] with β hβ
  exact hβ ε hε

/-! ## 2. Abstract counterexamples: non-uniformity on `(0, ∞)`, `[1, 2]`, and infinite sets -/

/-- Monotone abstract predicate `0 < β ∧ 1 ≤ β * ε` separating `PointwiseEventually`
from `UniformEventually` on the positive half-line `(0, ∞)`. -/
def counterexampleHalfLine (β ε : ℝ) : Prop :=
  0 < β ∧ 1 ≤ β * ε

theorem counterexampleHalfLine_pointwise : PointwiseEventually counterexampleHalfLine := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨ε⁻¹, fun β hβ => ?_⟩
  have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  refine ⟨lt_of_lt_of_le hinv_pos hβ, ?_⟩
  have hmul : ε⁻¹ * ε ≤ β * ε := mul_le_mul_of_nonneg_right hβ (le_of_lt hε)
  rwa [inv_mul_cancel₀ (ne_of_gt hε)] at hmul

theorem counterexampleHalfLine_pos_beta {β ε : ℝ} (h : counterexampleHalfLine β ε) : 0 < β :=
  h.1

theorem counterexampleHalfLine_mono_beta {β₁ β₂ ε : ℝ} (hβ : β₁ ≤ β₂)
    (h : counterexampleHalfLine β₁ ε) : counterexampleHalfLine β₂ ε := by
  have hε_pos : 0 < ε := by
    by_contra hε
    push Not at hε
    have hle : β₁ * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h.1) hε
    linarith [h.2]
  exact ⟨lt_of_lt_of_le h.1 hβ, le_trans h.2 (mul_le_mul_of_nonneg_right hβ (le_of_lt hε_pos))⟩

theorem counterexampleHalfLine_mono_eps {β ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : counterexampleHalfLine β ε₁) : counterexampleHalfLine β ε₂ :=
  ⟨h.1, le_trans h.2 (mul_le_mul_of_nonneg_left hε (le_of_lt h.1))⟩

/-- For every `β : ℝ`, there exists `ε > 0` where `counterexampleHalfLine β ε` fails. -/
theorem counterexampleHalfLine_not_all_pos (β : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ counterexampleHalfLine β ε := by
  have hm_pos : 0 < max β 1 := lt_of_lt_of_le zero_lt_one (le_max_right β 1)
  refine ⟨(2 * max β 1)⁻¹, inv_pos.mpr (by linarith), ?_⟩
  intro ⟨_, hmul⟩
  have hle : β ≤ max β 1 := le_max_left β 1
  have h2m_pos : 0 < 2 * max β 1 := by linarith
  have hprod : β * (2 * max β 1)⁻¹ ≤ (max β 1) * (2 * max β 1)⁻¹ :=
    mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos.mpr h2m_pos))
  have hhalf : (max β 1) * (2 * max β 1)⁻¹ = (2 : ℝ)⁻¹ := by
    field_simp [ne_of_gt hm_pos]
  linarith

theorem counterexampleHalfLine_not_uniform : ¬ UniformEventually counterexampleHalfLine := by
  intro hU
  rcases Filter.eventually_atTop.mp hU with ⟨β₀, hβ₀⟩
  rcases counterexampleHalfLine_not_all_pos β₀ with ⟨ε, hε, hnot⟩
  exact hnot (hβ₀ β₀ le_rfl ε hε)

/-- Pure quantifier logic does not promote `PointwiseEventually` to `UniformEventually`. -/
theorem not_pointwise_imp_uniform :
    ¬ (∀ P : ℝ → ℝ → Prop, PointwiseEventually P → UniformEventually P) := by
  intro h
  exact counterexampleHalfLine_not_uniform (h counterexampleHalfLine counterexampleHalfLine_pointwise)

/-- Abstract predicate satisfying `PointwiseEventually` with no shared threshold even on
the compact interval `[1, 2] ⊆ (0, ∞)` (showing compactness alone does not yield a
shared threshold without extra structure in `ε`). -/
def counterexampleCompact (β ε : ℝ) : Prop :=
  ε ≤ 1 ∨ 1 ≤ β * (ε - 1)

theorem counterexampleCompact_pointwise : PointwiseEventually counterexampleCompact := by
  intro ε _
  rw [Filter.eventually_atTop]
  by_cases hε : ε ≤ 1
  · exact ⟨0, fun _ _ => Or.inl hε⟩
  · push Not at hε
    have hsub : 0 < ε - 1 := sub_pos.mpr hε
    refine ⟨(ε - 1)⁻¹, fun β hβ => Or.inr ?_⟩
    have hmul : (ε - 1)⁻¹ * (ε - 1) ≤ β * (ε - 1) :=
      mul_le_mul_of_nonneg_right hβ (le_of_lt hsub)
    rwa [inv_mul_cancel₀ (ne_of_gt hsub)] at hmul

theorem counterexampleCompact_not_all_Icc (β : ℝ) :
    ∃ ε ∈ Set.Icc (1 : ℝ) 2, ¬ counterexampleCompact β ε := by
  have hm_ge : (1 : ℝ) ≤ max β 1 := le_max_right β 1
  have hm_pos : 0 < max β 1 := lt_of_lt_of_le zero_lt_one hm_ge
  have h2m_pos : 0 < 2 * max β 1 := by linarith
  set δ : ℝ := (2 * max β 1)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr h2m_pos
  have hδ_le : δ ≤ 1 := by
    rw [inv_le_one₀ h2m_pos]
    linarith
  refine ⟨1 + δ, ⟨by linarith, by linarith⟩, ?_⟩
  intro h
  rcases h with hle | hmul
  · linarith
  · have hsub : (1 + δ) - 1 = δ := by ring
    rw [hsub] at hmul
    have hprod : β * δ ≤ (max β 1) * δ :=
      mul_le_mul_of_nonneg_right (le_max_left β 1) (le_of_lt hδ_pos)
    have hhalf : (max β 1) * δ = (2 : ℝ)⁻¹ := by
      dsimp only [δ]
      field_simp [ne_of_gt hm_pos]
    linarith

theorem counterexampleCompact_not_shared_Icc :
    ¬ (∀ᶠ β in atTop, ∀ ε ∈ Set.Icc (1 : ℝ) 2, counterexampleCompact β ε) := by
  intro h
  rcases Filter.eventually_atTop.mp h with ⟨β₀, hβ₀⟩
  rcases counterexampleCompact_not_all_Icc β₀ with ⟨ε, hε, hnot⟩
  exact hnot (hβ₀ β₀ le_rfl ε hε)

/-- Sharpness of finiteness: for every infinite set `E : Set ℝ`, there exists a
predicate `P : ℝ → ℝ → Prop` satisfying `PointwiseEventually P` that admits no shared
threshold across `E`. -/
theorem infinite_subset_no_shared_threshold (E : Set ℝ) (hInf : E.Infinite) :
    ∃ P : ℝ → ℝ → Prop, PointwiseEventually P ∧ ¬ (∀ᶠ β in atTop, ∀ ε ∈ E, P β ε) := by
  let f : ℕ ↪ E := hInf.natEmbedding
  let P : ℝ → ℝ → Prop := fun β ε => ∀ k : ℕ, ε = (f k : ℝ) → (k : ℝ) ≤ β
  refine ⟨P, ?_, ?_⟩
  · intro ε _
    rw [Filter.eventually_atTop]
    by_cases h : ∃ k : ℕ, ε = (f k : ℝ)
    · rcases h with ⟨k₀, hk₀⟩
      refine ⟨(k₀ : ℝ), fun β hβ k hk => ?_⟩
      have hfk : f k = f k₀ := Subtype.ext (hk.symm.trans hk₀)
      have heq : k = k₀ := f.injective hfk
      simpa [heq] using hβ
    · push Not at h
      exact ⟨0, fun _ _ k hk => (h k hk).elim⟩
  · intro hShared
    rcases Filter.eventually_atTop.mp hShared with ⟨β₀, hβ₀⟩
    rcases exists_nat_gt β₀ with ⟨k, hk⟩
    have hP : P β₀ (f k : ℝ) := hβ₀ β₀ le_rfl (f k : ℝ) (f k).2
    have hle : (k : ℝ) ≤ β₀ := hP k rfl
    linarith

/-! ## 3. Abstract witness dependence on parameters `(β, ε)` -/

/-- Exact Skolemization of a pointwise-eventual existential statement: the threshold `β₀`
is a function of `ε > 0`, and the witness `w` is a function of both `ε` and `β ≥ β₀ ε`. -/
theorem pointwise_exists_skolem {W : Type*} (Φ : ℝ → ℝ → W → Prop) :
    PointwiseEventually (fun β ε => ∃ w : W, Φ β ε w) ↔
      ∃ β₀ : {ε : ℝ // 0 < ε} → ℝ,
        Nonempty ((ε : {ε : ℝ // 0 < ε}) → (β : ℝ) → β₀ ε ≤ β → {w : W // Φ β ε.1 w}) := by
  constructor
  · intro h
    have h' : ∀ ε : {ε : ℝ // 0 < ε}, ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∃ w : W, Φ β ε.1 w := by
      intro ε
      exact Filter.eventually_atTop.mp (h ε.1 ε.2)
    choose β₀ hβ₀ using h'
    refine ⟨β₀, ⟨fun ε β hβ => ?_⟩⟩
    exact ⟨Classical.choose (hβ₀ ε β hβ), Classical.choose_spec (hβ₀ ε β hβ)⟩
  · rintro ⟨β₀, ⟨f⟩⟩ ε hε
    rw [Filter.eventually_atTop]
    exact ⟨β₀ ⟨ε, hε⟩, fun β hβ => ⟨(f ⟨ε, hε⟩ β hβ).1, (f ⟨ε, hε⟩ β hβ).2⟩⟩

/-- Witness `β`-dependence obstruction: even under `UniformEventually`, a witness inside
`∃ w` cannot in general be chosen independent of `β` (for any threshold `β₀ : ℝ`). -/
theorem witness_beta_dependence_obstruction :
    UniformEventually (fun β (_ε : ℝ) => ∃ w : ℝ, w = β) ∧
      ∀ β₀ : ℝ, ¬ ∃ w : ℝ, ∀ β : ℝ, β₀ ≤ β → w = β := by
  constructor
  · exact Filter.Eventually.of_forall fun β _ _ => ⟨β, rfl⟩
  · rintro β₀ ⟨w, hw⟩
    have h0 : w = β₀ := hw β₀ le_rfl
    have h1 : w = β₀ + 1 := hw (β₀ + 1) (by linarith)
    linarith

/-- Witness `ε`-dependence obstruction: even under `UniformEventually`, a witness inside
`∃ w` cannot in general be shared across two distinct tolerances `ε₁ ≠ ε₂`. -/
theorem witness_eps_dependence_obstruction :
    UniformEventually (fun (_β : ℝ) ε => ∃ w : ℝ, w = ε) ∧
      ∀ {ε₁ ε₂ : ℝ}, ε₁ ≠ ε₂ → ¬ ∃ w : ℝ, w = ε₁ ∧ w = ε₂ := by
  constructor
  · exact Filter.Eventually.of_forall fun _ ε _ => ⟨ε, rfl⟩
  · rintro ε₁ ε₂ hne ⟨w, h1, h2⟩
    exact hne (h1.symm.trans h2)

/-- Combined `(β, ε)`-dependence obstruction: even under `UniformEventually`, a witness
may be forced to depend simultaneously on both `β` and `ε` (ruling out any `β`-independent
witness at fixed `ε`, any `ε`-independent witness at fixed `β` across distinct `ε₁ ≠ ε₂`,
and any constant witness). -/
theorem witness_joint_dependence_obstruction :
    UniformEventually (fun β ε => ∃ w : ℝ × ℝ, w = (β, ε)) ∧
      (∀ (β₀ ε : ℝ), ¬ ∃ w : ℝ × ℝ, ∀ β : ℝ, β₀ ≤ β → w = (β, ε)) ∧
      (∀ (β ε₁ ε₂ : ℝ), ε₁ ≠ ε₂ → ¬ ∃ w : ℝ × ℝ, w = (β, ε₁) ∧ w = (β, ε₂)) := by
  refine ⟨Filter.Eventually.of_forall fun β ε _ => ⟨(β, ε), rfl⟩, ?_, ?_⟩
  · rintro β₀ ε ⟨w, hw⟩
    have h0 : w.1 = β₀ := congrArg Prod.fst (hw β₀ le_rfl)
    have h1 : w.1 = β₀ + 1 := congrArg Prod.fst (hw (β₀ + 1) (by linarith))
    linarith
  · rintro β ε₁ ε₂ hne ⟨w, h1, h2⟩
    exact hne ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))

/-! ## 4. Instantiation to `YM.Massive.Goal` and `YM.Massive.TheoryAt` -/

/-- Explicit bundle of all ten existential witnesses inside `YM.Massive.TheoryAt βRef ε`
together with its sixteen requirements. Every field here sits inside the scope of both
`βRef` and `ε`. -/
structure TheoryWitness (βRef ε : ℝ) where
  seq : Sequence
  cal : Calibration seq
  fields : Fields
  massFields : MassFields
  signals : Signals
  bases : Bases fields
  momentum : Momentum fields
  kernel : Fields.Kernel fields
  vacua : Vacua fields
  continuation : Continuation fields
  beta_pos : 0 < βRef
  geometry : Geometry
  path : seq.Path βRef ε
  calSystem : cal.System
  signalsRead : signals.Read seq
  fieldsSystem : fields.System cal
  scaling : Fields.Scaling kernel seq cal
  euclidean : Fields.Euclidean kernel
  pcac : signals.PCAC fields massFields
  masses : signals.Masses
  stress : Physics.Stress fields momentum
  ward : Physics.Ward momentum kernel
  basesContent : bases.Content cal momentum
  basesComparison : bases.Comparison kernel
  continuationProduces : continuation.Produces kernel
  vacuaDecomposes : vacua.Decomposes kernel momentum bases

/-- `YM.Massive.TheoryAt βRef ε` is equivalent to nonemptiness of `TheoryWitness βRef ε`,
exposing all ten witnesses (`seq`, `cal`, `fields`, `massFields`, `signals`, `bases`,
`momentum`, `kernel`, `vacua`, `continuation`) inside its existential scope. -/
theorem theoryAt_iff_nonempty_witness (βRef ε : ℝ) :
    TheoryAt βRef ε ↔ Nonempty (TheoryWitness βRef ε) := by
  constructor
  · rintro ⟨C, P, F, m, s, B, T, S, V,
      hβ, hG, hPath, hPSys, hRead, hFSys, hScal, hEuc,
      hPCAC, hMass, hStr, hWard, hCont, hComp, ⟨w, hw⟩, hDec⟩
    exact ⟨{
      seq := C, cal := P, fields := F, massFields := m, signals := s,
      bases := B, momentum := T, kernel := S, vacua := V, continuation := w,
      beta_pos := hβ, geometry := hG, path := hPath, calSystem := hPSys,
      signalsRead := hRead, fieldsSystem := hFSys, scaling := hScal,
      euclidean := hEuc, pcac := hPCAC, masses := hMass, stress := hStr,
      ward := hWard, basesContent := hCont, basesComparison := hComp,
      continuationProduces := hw, vacuaDecomposes := hDec
    }⟩
  · rintro ⟨W⟩
    exact ⟨W.seq, W.cal, W.fields, W.massFields, W.signals, W.bases, W.momentum,
      W.kernel, W.vacua, W.beta_pos, W.geometry, W.path, W.calSystem, W.signalsRead,
      W.fieldsSystem, W.scaling, W.euclidean, W.pcac, W.masses, W.stress, W.ward,
      W.basesContent, W.basesComparison, ⟨W.continuation, W.continuationProduces⟩,
      W.vacuaDecomposes⟩

/-- `YM.Massive.Goal` is definitionally `PointwiseEventually YM.Massive.TheoryAt`. -/
theorem goal_iff_pointwiseEventually :
    Goal ↔ PointwiseEventually TheoryAt :=
  Iff.rfl

/-- Explicit threshold form of `YM.Massive.Goal`: for each `ε > 0`, an `ε`-dependent
threshold `β₀` beyond which `TheoryAt β ε` holds. -/
theorem goal_iff_exists_threshold :
    Goal ↔ ∀ ε : ℝ, 0 < ε → ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → TheoryAt β ε :=
  pointwiseEventually_iff_exists_threshold TheoryAt

/-- Exact characterization of `YM.Massive.Goal` over finite sets of positive tolerances:
`Goal` holds if and only if every finite set `S : Finset ℝ` of positive tolerances
admits a single shared threshold `β₀` beyond which `TheoryAt β ε` holds for all `ε ∈ S`. -/
theorem goal_iff_finset_shared_threshold :
    Goal ↔ FinsetSharedEventually TheoryAt :=
  pointwiseEventually_iff_finsetShared TheoryAt

/-- Treating `YM.Massive.Goal` as a hypothesis, any finite set `S : Finset ℝ` of positive
tolerances admits a shared coupling threshold `β₀ : ℝ`. -/
theorem goal_shared_threshold_finset (hGoal : Goal) (S : Finset ℝ)
    (hS : ∀ ε ∈ S, 0 < ε) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ ε ∈ S, TheoryAt β ε :=
  Filter.eventually_atTop.mp ((goal_iff_finset_shared_threshold).mp hGoal S hS)

/-- Treating `YM.Massive.Goal` as a hypothesis, any finite set `S : Finset ℝ` of positive
tolerances admits a shared threshold `β₀ ≥ c` for any prescribed lower bound `c : ℝ`. -/
theorem goal_shared_threshold_finset_ge (hGoal : Goal) (S : Finset ℝ)
    (hS : ∀ ε ∈ S, 0 < ε) (c : ℝ) :
    ∃ β₀ : ℝ, c ≤ β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ ε ∈ S, TheoryAt β ε :=
  pointwiseEventually_finset_exists_threshold_ge hGoal S hS c

/-- A uniform threshold over `(0, ∞)` implies `YM.Massive.Goal` (while the converse does
not follow from the quantifiers alone; this file does not decide whether `TheoryAt`
itself satisfies `UniformEventually`). -/
theorem uniform_theoryAt_imp_goal (hU : UniformEventually TheoryAt) : Goal :=
  uniformEventually_imp_pointwise hU

/-- Treating `YM.Massive.Goal` as a hypothesis, Skolemization yields an `ε`-dependent
threshold `β₀ : {ε : ℝ // 0 < ε} → ℝ` and a witness-choice map producing all ten
`TheoryWitness` components as functions of both `ε` and `β ≥ β₀ ε`. -/
theorem goal_parameter_dependent_witnesses (hGoal : Goal) :
    ∃ β₀ : {ε : ℝ // 0 < ε} → ℝ,
      Nonempty ((ε : {ε : ℝ // 0 < ε}) → (β : ℝ) → β₀ ε ≤ β → TheoryWitness β ε.1) := by
  have h' : ∀ ε : {ε : ℝ // 0 < ε}, ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → TheoryAt β ε.1 :=
    fun ε => Filter.eventually_atTop.mp (hGoal ε.1 ε.2)
  choose β₀ hβ₀ using h'
  refine ⟨β₀, ⟨fun ε β hβ => ?_⟩⟩
  exact Classical.choice ((theoryAt_iff_nonempty_witness β ε.1).mp (hβ₀ ε β hβ))

/-- Treating `YM.Massive.Goal` as a hypothesis, for any finite set `S : Finset ℝ` of
positive tolerances there is a single `S`-dependent shared threshold `βS : ℝ`, while all
ten `TheoryWitness` components may still depend on both `β ≥ βS` and `ε ∈ S`. -/
theorem goal_finset_shared_threshold_witnesses (hGoal : Goal) (S : Finset ℝ)
    (hS : ∀ ε ∈ S, 0 < ε) :
    ∃ βS : ℝ,
      Nonempty ((β : ℝ) → βS ≤ β → (ε : {e : ℝ // e ∈ S}) → TheoryWitness β ε.1) := by
  rcases goal_shared_threshold_finset hGoal S hS with ⟨βS, hβS⟩
  refine ⟨βS, ⟨fun β hβ ε => ?_⟩⟩
  exact Classical.choice ((theoryAt_iff_nonempty_witness β ε.1).mp (hβS β hβ ε.1 ε.2))

/--
**Summary:** Complete threshold-quantifier and witness-dependence characterization for
`YM.Massive.Goal` and `YM.Massive.TheoryAt`:
1. `Goal` is equivalent to having a shared threshold across every finite set of positive
   tolerances;
2. A uniform threshold over `(0, ∞)` implies `Goal`, whereas for abstract predicates
   `P : ℝ → ℝ → Prop`, `PointwiseEventually P` implies neither `UniformEventually P` nor
   a shared threshold on any infinite set `E : Set ℝ`;
3. Given `Goal`, Skolemization yields an `ε`-indexed threshold
   `β₀ : {ε : ℝ // 0 < ε} → ℝ` and a witness-choice map producing all ten
   `TheoryWitness` components as functions of `(ε, β)` for `β ≥ β₀ ε` (allowing
   thresholds to depend on `ε`—or, via item 1 and
   `goal_finset_shared_threshold_witnesses`, on a finite set `S`—and allowing all
   ten witnesses to depend on both `β` and `ε`), while abstract quantifier
   counterexamples show that neither `β`-independence nor `ε`-independence of
   witnesses follows from the quantifiers alone.
- **Upstream Source:** `YM.Massive.Target.Statement` (`Goal`, `TheoryAt`) and the witness
  types and fields referenced in `TheoryWitness`.
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/
theorem goal_threshold_quantifier_characterization :
    (Goal ↔ FinsetSharedEventually TheoryAt) ∧
    (UniformEventually TheoryAt → Goal) ∧
    (∃ P : ℝ → ℝ → Prop, PointwiseEventually P ∧ ¬ UniformEventually P) ∧
    (∀ E : Set ℝ, E.Infinite →
      ∃ P : ℝ → ℝ → Prop, PointwiseEventually P ∧ ¬ (∀ᶠ β in atTop, ∀ ε ∈ E, P β ε)) ∧
    (Goal → ∃ β₀ : {ε : ℝ // 0 < ε} → ℝ,
      Nonempty ((ε : {ε : ℝ // 0 < ε}) → (β : ℝ) → β₀ ε ≤ β → TheoryWitness β ε.1)) ∧
    (UniformEventually (fun β ε => ∃ w : ℝ × ℝ, w = (β, ε)) ∧
      (∀ (β₀ ε : ℝ), ¬ ∃ w : ℝ × ℝ, ∀ β : ℝ, β₀ ≤ β → w = (β, ε)) ∧
      (∀ (β ε₁ ε₂ : ℝ), ε₁ ≠ ε₂ → ¬ ∃ w : ℝ × ℝ, w = (β, ε₁) ∧ w = (β, ε₂))) :=
  ⟨goal_iff_finset_shared_threshold,
   uniform_theoryAt_imp_goal,
   ⟨counterexampleHalfLine, counterexampleHalfLine_pointwise, counterexampleHalfLine_not_uniform⟩,
   infinite_subset_no_shared_threshold,
   goal_parameter_dependent_witnesses,
   witness_joint_dependence_obstruction⟩

def t002_01_provenance : LeanProvenance where
  localDecl := ``goal_threshold_quantifier_characterization
  sources := [
    { moduleName := `YM.Massive.Target.Statement, declaration := ``YM.Massive.Goal },
    { moduleName := `YM.Massive.Target.Statement, declaration := ``YM.Massive.TheoryAt },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence },
    { moduleName := `YM.Massive.Target.Tower, declaration := ``YM.Massive.Sequence.Path },
    { moduleName := `YM.Massive.Target.Calibration, declaration := ``YM.Massive.Calibration },
    { moduleName := `YM.Massive.Target.Calibration, declaration := ``YM.Massive.Calibration.System },
    { moduleName := `YM.Massive.Target.Covers, declaration := ``YM.Massive.Geometry },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.System },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Kernel },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Scaling },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Euclidean },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.MassFields },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.Read },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.PCAC },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Signals.Masses },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Bases },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Bases.Content },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Bases.Comparison },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Momentum },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Physics.Stress },
    { moduleName := `YM.Massive.Target.Physics, declaration := ``YM.Massive.Physics.Ward },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Continuation },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Continuation.Produces },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua },
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in t002_01_provenance.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Extensions.T002_01
