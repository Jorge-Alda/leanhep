import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Real

/-! # The contact mass of a two-point measure

For fixed field insertions the pinned `Fields.Kernel` gives a complex number at
each ordered pair of positions. The estimate in `Fields.Scaling.uniform` concerns
compact subsets of `YM.conf 2` at arity two. In relative coordinates this excludes
the origin.

To apply the measure model below one must specify a channel which depends only on
the relative coordinate, and identify its separated data with a finite positive
Borel measure on punctured Euclidean four-space. For example, a real nonnegative
measurable density of finite integral there defines such a measure with respect
to Lebesgue volume. We allow any finite positive measure extending these data
across the origin. Requiring a density on the *whole* space would also fix the
mass of the singleton to zero. The measure representation is an additional
hypothesis on the chosen channel.
-/

namespace LeanHEP.Topics.ContinuumQCD.ContactMass

open MeasureTheory Set YM
open scoped NNReal

/-- Two positions are separated exactly when their relative coordinate is nonzero. -/
theorem mem_conf_two_iff (p : Points 2) :
    p ∈ conf 2 ↔ p 0 - p 1 ≠ 0 := by
  rw [sub_ne_zero]
  constructor
  · intro hp heq
    exact (by decide : (0 : Fin 2) ≠ 1) (hp heq)
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim

/-- Relative positions where the insertions are separated. -/
abbrev punctured : Set E4 := ({0} : Set E4)ᶜ

/-- Agreement on punctured space determines the entire measure once the mass of
the origin is specified. The coefficient below is the actual singleton mass of ν. -/
theorem eq_restrict_add_atom {μ ν : Measure E4}
    (h : ν.restrict punctured = μ.restrict punctured) :
    ν = μ.restrict punctured + ν {0} • Measure.dirac 0 := by
  rw [← h, ← Measure.restrict_singleton]
  exact (Measure.restrict_compl_add_restrict (measurableSet_singleton (0 : E4))).symm

/-- For finite measures agreeing on punctured space, the difference of the total
masses equals the difference of the two contact masses, with the same sign. -/
theorem total_mass_sub {μ ν : Measure E4} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ν.restrict punctured = μ.restrict punctured) :
    ν.real univ - μ.real univ = ν.real {0} - μ.real {0} := by
  have hoff : ν.real punctured = μ.real punctured := by
    simpa only [measureReal_restrict_apply_univ] using
      congrArg (fun m : Measure E4 => m.real univ) h
  have hν := measureReal_add_measureReal_compl (μ := ν) (measurableSet_singleton (0 : E4))
  have hμ := measureReal_add_measureReal_compl (μ := μ) (measurableSet_singleton (0 : E4))
  change ν.real {0} + ν.real punctured = ν.real univ at hν
  change μ.real {0} + μ.real punctured = μ.real univ at hμ
  linarith

/-- With the punctured restriction of a finite measure fixed, a real number is
attainable as the total mass of a finite extension exactly when it is at least
the mass on punctured space. The endpoint is attained by the restriction itself. -/
theorem attainable_total_mass (μ : Measure E4) [IsFiniteMeasure μ] (t : ℝ) :
    (∃ ν : Measure E4, IsFiniteMeasure ν ∧
      ν.restrict punctured = μ.restrict punctured ∧ ν.real univ = t) ↔
      μ.real punctured ≤ t := by
  classical
  constructor
  · rintro ⟨ν, hfin, h, rfl⟩
    rw [← measureReal_restrict_apply_univ (μ := μ) punctured, ← h,
      measureReal_restrict_apply_univ]
    exact measureReal_mono (subset_univ punctured)
  · intro ht
    let c : ℝ≥0 := ⟨t - μ.real punctured, sub_nonneg.mpr ht⟩
    refine ⟨μ.restrict punctured + c • Measure.dirac 0, inferInstance, ?_, ?_⟩
    · simp [Measure.restrict_restrict_of_subset (Subset.rfl : punctured ⊆ punctured),
        restrict_dirac, punctured]
    · rw [measureReal_add_apply, measureReal_restrict_apply_univ,
        measureReal_nnreal_smul_apply]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one]
      change μ.real punctured + (t - μ.real punctured) = t
      abel

/-- Pinned declarations fixing the four-space, the separated domain and the
scope of the upstream uniform estimate. -/
def sources : LeanProvenance where
  localDecl := ``attainable_total_mass
  sources := [
    { moduleName := `YM.Space.Configurations, declaration := ``YM.E4 },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.Points },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Kernel },
    { moduleName := `YM.Massive.Target.Euclidean, declaration := ``YM.Massive.Fields.Scaling.uniform }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in sources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.ContactMass
