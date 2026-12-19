import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! # Comparing the two expressions in Ai:2020ptm#EQ-13 at angle π

At complex mass 1, write b for the value of β and c for its derivative
with respect to the squared mass. The note attached to EQ-13 gives
the sum-first expression on the left and the volume-first expression
on the right. These lemmas compare those expressions after evaluation.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_90

/-- At angle π the two expressions agree precisely at a stationary mass. -/
theorem eq_at_pi_iff (b c : ℝ) :
    (-2 * (c : ℂ) * (Real.cos Real.pi : ℝ) -
        Complex.I * (b : ℂ) * (Real.sin Real.pi : ℝ) = -2 * (c : ℂ)) ↔ c = 0 := by
  rw [Real.cos_pi, Real.sin_pi]
  constructor
  · intro h
    have hr := congrArg Complex.re h
    norm_num [Complex.mul_re] at hr
    linarith
  · rintro rfl
    norm_num

/-- A positive, nonconstant radial scale realizes the stationary case at mass 1. -/
theorem positive_scale_at_stationary_mass :
    (∀ s : ℝ, 0 < 1 + (s - 1)^2) ∧
      HasDerivAt (fun s : ℝ => 1 + (s - 1)^2) 0 1 := by
  constructor
  · intro s
    positivity
  · simpa using ((((hasDerivAt_id (1 : ℝ)).sub_const 1).pow 2).const_add 1)

end LeanHEP.Topics.StrongCP.Audits.R001_90
