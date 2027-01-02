import LeanHEP.Topics.StrongCP.Extensions.T001_226

namespace LeanHEP.Topics.StrongCP.Audits.R001_226

open Real Filter Topology
open LeanHEP.Topics.StrongCP.Extensions.T001_226

/-- At cutoff one and angle 2π/3 the leading Dirichlet coefficient vanishes.
The next coefficient is positive and fixes the order of the asymptotic expansion. -/
theorem cubic_root_coefficients :
    coeff 1 (2 * π / 3) 0 = 0 ∧ coeff 1 (2 * π / 3) 1 = 1 / 2 ∧
      order 1 (2 * π / 3) = 1 := by
  have halfAngle : 2 * π / 3 / 2 = π / 3 := by ring
  have fullAngle : ((↑(1 : ℕ) : ℝ) + 1 / 2) * (2 * π / 3) = π := by
    push_cast
    ring
  have hs : sin (2 * π / 3 / 2) ≠ 0 := by
    rw [halfAngle, sin_pi_div_three]
    positivity
  have hz : coeff 1 (2 * π / 3) 0 = 0 :=
    (coeff_zero_iff 1 _).2 ⟨hs, by rw [fullAngle, sin_pi]⟩
  refine ⟨hz, ?_, by simp [order, hz]⟩
  rw [coeff_one_at_root hz hs, fullAngle, halfAngle, cos_pi, cos_pi_div_three,
    sq_sin_pi_div_three]
  norm_num

/-- At cutoff one and angle 2π/3 the trace is eventually positive for every
positive coupling, and its negative logarithm divided by β tends to ω/2 − 2K exp(−S). -/
theorem cubic_root_log_rate (K S ω : ℝ) (hK : 0 < K) :
    (∀ᶠ β in atTop, 0 < Z 1 (2 * π / 3) K S ω β) ∧
      Tendsto (fun β => -log (Z 1 (2 * π / 3) K S ω β) / β)
        atTop (𝓝 (ω / 2 - rate K S)) := by
  obtain ⟨_, hcoeff, horder⟩ := cubic_root_coefficients
  have hp : 0 < coeff 1 (2 * π / 3) (order 1 (2 * π / 3)) := by
    rw [horder, hcoeff]
    norm_num
  have h := real_log_limit 1 (2 * π / 3) K S ω hK hp
  exact ⟨h.1, h.2.1⟩

end LeanHEP.Topics.StrongCP.Audits.R001_226
