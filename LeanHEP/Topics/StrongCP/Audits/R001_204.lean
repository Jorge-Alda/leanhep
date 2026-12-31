/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_204

/-!
# R001-204

Compare the symmetric momentum cutoff with the whole-line integral at
amplitude 2, mass 1 and radius 3. The zero-radius test keeps the same
amplitude and mass and changes only the window.
-/

set_option autoImplicit false

namespace LeanHEP.Topics.StrongCP.Audits.R001_204

open LeanHEP.Topics.StrongCP.Extensions
open T001_204 Filter Topology MeasureTheory

noncomputable section

def integrand (R p : ℝ) : ℝ :=
  (p ^ 2 / (p ^ 2 + (1 : ℝ) ^ 2)) * sincKernel R p

/-- At positive radius the symmetric cutoff converges to a positive value.
The untruncated Lebesgue integral returns Lean's default zero for a
nonintegrable function. -/
theorem cutoff_vs_integral :
    ¬ Integrable (integrand 3) volume ∧
    (∫ p : ℝ, integrand 3 p) = 0 ∧
    Tendsto (fun M : ℝ => 2 * ∫ p in (-M)..M, integrand 3 p)
      atTop (𝓝 (2 * Real.exp (-3))) ∧
    0 < 2 * Real.exp (-3) := by
  have hn : ¬ Integrable (integrand 3) volume :=
    not_integrable_correlator_sinc (mK := 1) (R := 3) (by norm_num) (by norm_num)
  refine ⟨hn, integral_undef hn, ?_, by positivity⟩
  have h := tendsto_sharpSusceptibility_fourier_improper 2
    (mK := 1) (R := 3) (by norm_num) (by norm_num)
  rw [sharpSusceptibility_eq_exp 2 1 (by norm_num : (0 : ℝ) ≤ 3)] at h
  simpa only [integrand, neg_mul, one_mul] using h

/-- At zero radius the cutoff limit vanishes, but the position-space
definition retains the contact term. -/
theorem zero_radius :
    (∀ M : ℝ, (2 : ℝ) * (∫ p in (-M)..M, integrand 0 p) = 0) ∧
    sharpSusceptibility 2 0 1 = 2 := by
  refine ⟨fun M => ?_, sharpSusceptibility_zero_radius 2 1⟩
  simp [integrand, sincKernel_zero_radius]

/-- At the positive test point the sharp value lies strictly below the
four-dimensional Gaussian value. -/
theorem strict_comparison :
    2 * Real.exp (-3) < T001_199.gaussianSusceptibility 2 3 1 := by
  have h := sharpSusceptibility_lt_gaussianSusceptibility
    (χ₀ := 2) (R := 3) (mK := 1) (by norm_num) (by norm_num) (by norm_num)
  rw [sharpSusceptibility_eq_exp 2 1 (by norm_num : (0 : ℝ) ≤ 3)] at h
  simpa only [neg_mul, one_mul] using h

end
end LeanHEP.Topics.StrongCP.Audits.R001_204
