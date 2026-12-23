import LeanHEP.Topics.StrongCP.Extensions.T001_120

/-!
# Contact at the upper endpoint of a half-period

We take mass 2, period 4 and displacement 1. The window ends at the
insertion. Its smooth contribution is negative and its contact contribution
is positive for both prescriptions.

Signed by @arossia94 · gpt-6.2-astra · ultra
-/

open MeasureTheory
open LeanHEP.Topics.StrongCP.Extensions.T001_120

namespace LeanHEP.Topics.StrongCP.Audits.R001_120

/-- At each symmetric cutoff the integral is one third of the value assigned
by the closed-window measure with the same parameters. -/
theorem upper_endpoint_values (N : ℕ) :
    (∫ t in (-2 : ℝ)..0, modeVelocity 2 4 1 N t 0) = 1 / (32 * Real.pi ^ 2) ∧
    RotorWindow.integral 2 4 1 0 (-2) 0 = 3 / (32 * Real.pi ^ 2) := by
  have hreflect := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1/2) (kernel N)
  simp_rw [kernel_even, neg_zero, half_mass] at hreflect
  constructor
  · rw [physical_window (by norm_num) (by norm_num), zero_div,
      show (-2 : ℝ) / 4 = -(1/2) by norm_num, density_window, ← hreflect]
    unfold rotorContactSusceptibility rotorSmoothTerm
    field_simp [Real.pi_ne_zero] <;> ring
  · rw [RotorWindow.integral_eq _ _ _ _ _ _ (by norm_num),
      if_pos (show (0 : ℝ) ∈ Set.Icc (-2) 0 by constructor <;> norm_num)]
    unfold rotorContactSusceptibility rotorSmoothTerm
    field_simp [Real.pi_ne_zero] <;> ring

end LeanHEP.Topics.StrongCP.Audits.R001_120
