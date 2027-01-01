/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Audits.R002_26

/-!
# Review of the corrected Aguado source references

Check the complete source coordinates of EQ-03, EQ-04 and EQ-08 against
`main.tex` in hep-lat/0503015v2. The EQ-03 label identifies the printed
display. The Lean bound uses the corrected unscaled weight `a⁴`.

The one-cell example from R002-26 also tests the extra contact hypothesis
in the perturbative estimate. Its annulus integral is eight.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R_F002_26

open MeasureTheory
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_26
open LeanHEP.Topics.ContinuumQCD.Audits.R002_26

/-- Pair each registry ID with its file, inclusive range and equation label. -/
theorem restored_source_coordinates :
    (unscaled_eq03_provenance.registryId, unscaled_eq03_provenance.source) =
      ("Aguado:2005kp#EQ-03", ⟨"Aguado:2005kp", "hep-lat/0503015v2", "main.tex",
        207, 212, some "ineq"⟩) ∧
    (chiT_decomp_provenance.registryId, chiT_decomp_provenance.source) =
      ("Aguado:2005kp#EQ-04", ⟨"Aguado:2005kp", "hep-lat/0503015v2", "main.tex",
        213, 219, some "canc"⟩) ∧
    (annulus_bound_provenance.registryId, annulus_bound_provenance.source) =
      ("Aguado:2005kp#EQ-08", ⟨"Aguado:2005kp", "hep-lat/0503015v2", "main.tex",
        295, 300, some "replace"⟩) := by
  exact ⟨rfl, rfl, rfl⟩

/-- For this profile at spacing one half and positive β, the perturbative estimate holds
exactly when the contact bound holds. The threshold is `c = β²`. -/
theorem contact_threshold {β c : ℝ} (hβ : 0 < β) :
    (∫ y in annulus (3 / 4) (3 / 2), testProfile y) ≤
      2 * c / (β ^ 2 * exampleCorrelator.a ^ 2) ↔
    exampleCorrelator.q2 ≤ c / β ^ 2 := by
  constructor
  · rw [testProfile_integral]
    change 8 ≤ 2 * c / (β ^ 2 * (1 / 2 : ℝ) ^ 2) → 1 ≤ c / β ^ 2
    rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    intro h
    linarith
  · intro hc
    have hsep : exampleCorrelator.a * (Real.sqrt 2 / 2) < 3 / 4 := by
      change (1 / 2 : ℝ) * (Real.sqrt 2 / 2) < 3 / 4
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact annulus_bound_with_perturbative_contact exampleCorrelator hsep hβ hc
      testProfile_integrable (Filter.Eventually.of_forall testProfile_nonneg)
      (Filter.Eventually.of_forall fun y => (testProfile_relative_eq y).le)

/-- At β = 2, the bound is attained for c = 4 and fails for c = 3. -/
theorem sharp_contact_example :
    (∫ y in annulus (3 / 4) (3 / 2), testProfile y) =
      2 * 4 / ((2 : ℝ) ^ 2 * exampleCorrelator.a ^ 2) ∧
    2 * 3 / ((2 : ℝ) ^ 2 * exampleCorrelator.a ^ 2) <
      (∫ y in annulus (3 / 4) (3 / 2), testProfile y) := by
  rw [testProfile_integral]
  norm_num [exampleCorrelator]

end LeanHEP.Topics.ContinuumQCD.Audits.R_F002_26
