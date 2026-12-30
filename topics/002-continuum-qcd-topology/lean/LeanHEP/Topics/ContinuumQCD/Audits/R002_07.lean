/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_07

/-!
# Variance of two separated component values

Two equally weighted values `c - d` and `c + d` allow us to vary the mean
and the dispersion independently. Given a vacuum decomposition, we also check
the strict second-moment inequality at a separated input with unequal components.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_07

open MeasureTheory
open scoped ENNReal
open YM (Points conf)
open YM.Massive
open Extensions.T002_07

/-- Under the symmetric two-point law, the mean is `c` and the variance is
`‖d‖²`. The two component values agree with the mean exactly when `d = 0`. -/
theorem symmetric_pair_moments (c d : ℂ) :
    let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true
    let f : Bool → ℂ := fun b => c + d * (if b then 1 else -1)
    (∫ b, f b ∂μ) = c ∧
      (∫ b, ‖f b - c‖ ^ 2 ∂μ) = ‖d‖ ^ 2 ∧
      (∫ b, ‖f b‖ ^ 2 ∂μ) = ‖c‖ ^ 2 + ‖d‖ ^ 2 ∧
      ((∀ b, f b = c) ↔ d = 0) := by
  intro μ f
  let s : Bool → ℂ := fun b => if b then 1 else -1
  obtain ⟨hprob, hsupp, hs, hsmean, _, _⟩ := average_does_not_determine_components_example
  haveI : IsProbabilityMeasure μ := hprob
  change (∫ b, s b ∂μ) = 0 at hsmean
  have hs_int : Integrable s μ := integrable_of_continuous_compact hs
  have hmean : (∫ b, f b ∂μ) = c := by
    change (∫ b, c + d * s b ∂μ) = c
    rw [integral_add (integrable_const c) (hs_int.const_mul d), integral_const_mul]
    rw [hsmean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hdiff : (fun b => ‖f b - c‖ ^ 2) = fun _ => ‖d‖ ^ 2 := by
    funext b
    cases b <;> simp [f]
  have hvar : (∫ b, ‖f b - c‖ ^ 2 ∂μ) = ‖d‖ ^ 2 := by
    rw [hdiff, integral_const, probReal_univ, one_smul]
  have hf : Continuous f := continuous_of_discreteTopology
  have hid := integral_norm_sq_sub_mean_eq (μ := μ) hf
  rw [hmean, hvar] at hid
  refine ⟨hmean, hvar, by linarith, ?_⟩
  rw [forall_eq_const_iff_integral_norm_sq_sub_eq_zero hsupp hf c, hvar]
  simp

/-- Given a vacuum decomposition, two unequal component values at a separated
input force its second moment to exceed the squared norm of its ensemble value. -/
theorem second_moment_gt_of_distinct_components {F : Fields} {P : Vacua F}
    {S : Fields.Kernel F} {T : Momentum F} {X : Bases F}
    (hDec : P.Decomposes S T X) {n : ℕ} {x : Points n} (hx : x ∈ conf n)
    (v : Fin n → F.W) {p q : P.X} (hpq : P.ensemble p n x v ≠ P.ensemble q n x v) :
    ‖S n x v‖ ^ 2 < ∫ i, ‖P.ensemble i n x v‖ ^ 2 ∂P.μ := by
  have hn : meanSquaredDeviation P S n x v ≠ 0 := by
    intro hz
    have hall := (forall_component_eq_ensemble_iff_meanSquaredDeviation_eq_zero hDec hx v).2 hz
    exact hpq ((hall p).trans (hall q).symm)
  have hpos := lt_of_le_of_ne (meanSquaredDeviation_nonneg P S n x v) hn.symm
  rwa [meanSquaredDeviation_eq_sub_norm_sq hDec hx v, sub_pos] at hpos

def reviewSources : LeanProvenance where
  localDecl := ``second_moment_gt_of_distinct_components
  sources := [
    { moduleName := `YM.Massive.Target.Wightman, declaration := ``YM.Massive.Vacua.Decomposes },
    { moduleName := `YM.Space.Configurations, declaration := ``YM.conf }]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_07
