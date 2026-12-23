import LeanHEP.Topics.StrongCP.Extensions.T001_116

/-!
# Testing the shifted sine formula at unequal masses

At s = π, outside the quadrant of Ai:2025quf, Eq. `eq:xi-varphiu-varphid`,
the masses 3 and 5 keep the printed denominator positive. Completing two
squares gives a global minimum independently of the radius criterion.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_116

open Real LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_116

/-- At strength 15/4 the exact current and the formula at the minimizing
sum both give 3. At the unshifted argument π the formula gives zero. -/
theorem regular_shift :
    let u := π / 2
    let v := arccos (4 / 5)
    IsGlobalMinimizer (reducedPotential 3 5 (15 / 4) π) u v ∧
    (15 / 4) * sin (π - u - v) = 3 ∧
    largeLambdaSineFormula 3 5 (u + v) = 3 ∧
    0 < 1 / (3 : ℝ)^2 + 1 / (5 : ℝ)^2 + 2 * cos π / (3 * 5) ∧
    largeLambdaSineFormula 3 5 π = 0 := by
  intro u v
  have cv : cos v = 4 / 5 := cos_arccos (by norm_num) (by norm_num)
  have sv : sin v = 3 / 5 := by
    unfold v
    rw [sin_arccos, show 1 - (4 / 5 : ℝ)^2 = (3 / 5 : ℝ)^2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  have squares (x y : ℝ) :
      8 * reducedPotential 3 5 (15 / 4) π x y + 50 =
        (3 * cos x + 5 * cos y - 4)^2 + (3 * sin x - 5 * sin y)^2 := by
    rw [reducedPotential, sub_sub, cos_pi_sub, cos_add]
    linear_combination -9 * sin_sq_add_cos_sq x - 25 * sin_sq_add_cos_sq y
  have hm : IsGlobalMinimizer (reducedPotential 3 5 (15 / 4) π) u v := by
    intro x y
    have h := squares u v
    rw [show u = π / 2 from rfl, cos_pi_div_two, sin_pi_div_two, cv, sv] at h
    linarith only [h, squares x y, sq_nonneg (3 * cos x + 5 * cos y - 4),
      sq_nonneg (3 * sin x - 5 * sin y)]
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · rw [sub_sub, sin_pi_sub, sin_add, show u = π / 2 from rfl, sin_pi_div_two,
      cos_pi_div_two, cv]
    ring
  · rw [← (min_printed_at_shifted_sum (by norm_num) (by norm_num) hm).2,
      show u = π / 2 from rfl, sin_pi_div_two, mul_one]
  · norm_num
  · simp [largeLambdaSineFormula]

/-- For masses 1 and 2, both endpoints of the open interval of
nonzero currents at π admit a minimizing pair with zero current. -/
theorem threshold_pairs :
    (IsGlobalMinimizer (reducedPotential 1 2 (2 / 3) π) 0 0 ∧
      (2 / 3) * sin (π - 0 - 0) = 0) ∧
    (IsGlobalMinimizer (reducedPotential 1 2 2 π) π 0 ∧
      2 * sin (π - π - 0) = 0) := by
  refine ⟨⟨?_, by simp⟩, ⟨?_, by simp⟩⟩
  · apply (pi_global_min_iff (by norm_num) (by norm_num) (by norm_num) _ _).mpr
    norm_num [radius, Real.sqrt_eq_iff_mul_self_eq, min_def, max_def, abs_of_neg]
  · apply (pi_global_min_iff (by norm_num) (by norm_num) (by norm_num) _ _).mpr
    norm_num [radius, min_def, max_def, abs_of_neg]

def provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Audits.R001_116.regular_shift"
  kind := .extension
  source := ⟨"Ai:2025quf", "2511.04216v1", "clearingcomment.tex", 204, 209,
    some "eq:xi-varphiu-varphid"⟩
  validityLimits := ["Ai:2025quf#LIMIT-01"]
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end LeanHEP.Topics.StrongCP.Audits.R001_116
