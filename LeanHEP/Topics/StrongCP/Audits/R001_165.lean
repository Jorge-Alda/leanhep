import LeanHEP.Topics.StrongCP.Extensions.T001_165

/-!
# Size of the normalized shift at a Dirichlet zero

In the Gaussian window model of T001-165, take one window plaquette, unit coupling,
unit source, and the cutoff `N = 1`. At the root `γ = 2π/3`, changing the interface
parameter from `κ = -1` to `κ = 0` produces a finite shift in the normalized expectation.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_165

open LeanHEP.Topics.StrongCP.Extensions.T001_165 Filter Topology

noncomputable section

/-- The window, source, coupling, and sector cutoff are fixed as the exterior grows. -/
def rootExpectation (κ : ℝ) (P2 : ℕ) : ℂ :=
  ECoupledTrunc 1 P2 1 1 κ (2 * Real.pi / 3) (expObs (fun _ : Fin 1 => 1))

theorem rootExpectation_limit (κ : ℝ) :
    Tendsto (rootExpectation κ) atTop
      (𝓝 (Complex.exp (1 / 2) *
        (1 + ((1 + κ : ℝ) : ℂ) * Complex.I / (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)))) := by
  have h := (coupled_interface_factorization_comparison (P1 := 1) (β := 1)
    (by decide) (by norm_num) κ (fun _ => 1)).2.2 1 1 (by decide) (by decide) (by decide)
  norm_num [rootExpectation, cSqSum, cSum, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring,
    Real.tan_pi_div_three] at h ⊢
  exact h

/-- The difference between the bare interface and the decoupled interface has a nonzero limit. -/
theorem interface_difference_limit :
    Tendsto (fun P2 => rootExpectation 0 P2 - rootExpectation (-1) P2) atTop
      (𝓝 (Complex.exp (1 / 2) * (Complex.I / (Real.pi : ℂ) * (Real.sqrt 3 : ℂ)))) := by
  have h := (rootExpectation_limit 0).sub (rootExpectation_limit (-1))
  simpa [mul_add] using h

theorem interface_difference_not_tendsto_zero :
    ¬ Tendsto (fun P2 => rootExpectation 0 P2 - rootExpectation (-1) P2) atTop (𝓝 0) := by
  intro h
  have hzero := tendsto_nhds_unique interface_difference_limit h
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hs)) hzero

end

end LeanHEP.Topics.StrongCP.Audits.R001_165
