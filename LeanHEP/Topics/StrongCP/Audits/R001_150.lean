import LeanHEP.Topics.StrongCP.Extensions.T001_150

/-!
# Two representatives of a minimum at the antipode

The principal window in the error estimate matters even with unequal, positive
masses and a nonzero denominator. At masses 1 and 2, the zero criterion and the
boundary minimum have distinct thresholds, respectively 2/3 and 2.
-/

open Real
open LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_150

namespace LeanHEP.Topics.StrongCP.Audits.R001_150

/-- At the equality case of the zero criterion there is a defined minimum. -/
theorem zero_at_threshold :
    ∃ u v, IsGlobalMinimizer (reducedPotential 1 2 (2 / 3) π) u v ∧
      cos ((u - v) / 4) ≠ 0 ∧ K 1 2 u v = 0 := by
  obtain ⟨u, v, hmin, hcos⟩ := exists_defined_min 1 2 (2 / 3) π
  refine ⟨u, v, hmin, hcos, ?_⟩
  apply (K_min_eq_zero_iff (by norm_num) (by norm_num) (by norm_num) hmin hcos).mpr
  exact Or.inr ⟨cos_pi, by norm_num⟩

/-- Moving from π to −π preserves the minimum and the sine sign condition.
Both lifts have a nonzero denominator. Only the first gives the constrained
value, and the second has absolute error three for every c ≥ 2. -/
theorem antipodal_lifts {c : ℝ} (hc : 2 ≤ c) :
    IsGlobalMinimizer (reducedPotential 1 2 c π) π 0 ∧
    IsGlobalMinimizer (reducedPotential 1 2 c π) (-π) 0 ∧
    cos ((π - 0) / 4) ≠ 0 ∧ cos ((-π - 0) / 4) ≠ 0 ∧
    0 ≤ sin (-π) ∧ K 1 2 π 0 = -(3 / 2) ∧ K 1 2 (-π) 0 = 3 / 2 ∧
    K 1 2 π 0 = Kstar 1 2 π ∧ |K 1 2 (-π) 0 - Kstar 1 2 π| = 3 := by
  obtain ⟨hpos, hK⟩ := pi_boundary_min (a := 1) (b := 2) (c := c)
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have he : reducedPotential 1 2 c π (-π) 0 = reducedPotential 1 2 c π π 0 := by
    simp only [reducedPotential, sub_zero, sub_neg_eq_add, ← two_mul, cos_two_pi,
      sub_self, cos_zero, cos_neg]
  have hD : cos (π / 4) ≠ 0 := by rw [cos_pi_div_four]; positivity
  have hn : K 1 2 (-π) 0 = -K 1 2 π 0 := by simpa using K_neg 1 2 π 0
  refine ⟨hpos, fun x y => he.le.trans (hpos x y), by simp,
    by rw [sub_zero, neg_div, cos_neg]; exact hD, by simp, ?_⟩
  rw [hn, hK, Kstar_pi (by norm_num) (by norm_num)]
  norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_150
