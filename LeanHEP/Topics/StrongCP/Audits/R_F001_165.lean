import LeanHEP.Topics.StrongCP.Extensions.T001_165

/-!
# Cancellation at the first Dirichlet root

Fix one window plaquette, β = 1, N = 1 and γ = 2π/3. The same imaginary source
is used for every interface parameter κ. At κ = 0 its normalized limit is zero
even though the shift from κ = -1 is nonzero.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_165

open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165
open Filter Topology

noncomputable section

def tunedSource : Fin 1 → ℂ := fun _ => Complex.I * (Real.pi : ℂ) / (Real.sqrt 3 : ℂ)

theorem tunedSource_sum_ne_zero : cSum tunedSource ≠ 0 := by
  simp only [cSum, Fin.sum_univ_one, tunedSource]
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (Complex.ofReal_ne_zero.mpr (by positivity))

/-- After removal of the common Gaussian factor the denominator has a nonzero
first-order coefficient, even though its constant term vanishes. -/
theorem firstRoot_denominator :
    dirichletKernel 1 (2 * Real.pi / 3) = 0 ∧
    -(2 * (Real.pi : ℂ) ^ 2) * dirichletMom2 1 (2 * Real.pi / 3) ≠ 0 := by
  have h := dirichlet_at_root (N := 1) (k := 1) (by decide) (by decide) (by decide)
  norm_num at h
  exact ⟨h.1, mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))) h.2.1⟩

/-- For κ = 0 the numerator loses even its first-order term. Here P = 1 + r. -/
theorem firstRoot_scaled_numerator :
    Tendsto (fun r : ℕ => ((1 + r : ℕ) : ℂ) *
      (ZWindowTrunc 1 r 1 1 (2 * Real.pi / 3) (expObs tunedSource) /
        (gVillainPer (1 + r) 1 0 : ℂ))) atTop (𝓝 0) := by
  have h := dirichlet_at_root (N := 1) (k := 1) (by decide) (by decide) (by decide)
  norm_num [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three] at h
  have hm := (div_eq_iff (neg_ne_zero.mpr h.2.1)).mp h.2.2
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : cSum tunedSource * dirichletMom1 1 (2 * Real.pi / 3) =
      (Real.pi : ℂ) * dirichletMom2 1 (2 * Real.pi / 3) := by
    rw [hm]
    simp only [cSum, Fin.sum_univ_one, tunedSource]
    field_simp
    linear_combination -dirichletMom2 1 (2 * Real.pi / 3) * Complex.I_sq
  have ht := tendsto_P_mul_ZWindowTrunc_at_root (P1 := 1) (β := 1)
    (by decide) (by norm_num) firstRoot_denominator.1 tunedSource
  rw [mul_assoc (2 * (Real.pi : ℂ)) (cSum tunedSource), hc] at ht
  convert ht using 2
  rw [Complex.ofReal_one]
  ring

/-- At the same root the normalized limit is linear in κ for this choice of source. -/
theorem tuned_limit (κ : ℝ) :
    Tendsto (fun r : ℕ => ECoupledTrunc 1 r 1 1 κ (2 * Real.pi / 3) (expObs tunedSource))
      atTop (𝓝 (Complex.exp (cSqSum tunedSource / 2) * (-(κ : ℂ)))) := by
  have h := (coupled_interface_factorization_comparison (P1 := 1) (β := 1)
    (by decide) (by norm_num) κ tunedSource).2.2 1 1 (by decide) (by decide) (by decide)
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsum : cSum tunedSource = Complex.I * (Real.pi : ℂ) / (Real.sqrt 3 : ℂ) := by
    simp [cSum, tunedSource]
  norm_num [show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.tan_pi_div_three, hsum] at h
  have hc : 1 + (1 + (κ : ℂ)) * Complex.I *
      (Complex.I * (Real.pi : ℂ) / (Real.sqrt 3 : ℂ)) / (Real.pi : ℂ) *
      (Real.sqrt 3 : ℂ) = -(κ : ℂ) := by
    field_simp
    linear_combination (1 + (κ : ℂ)) * Complex.I_sq
  rwa [hc] at h

theorem cancellation_and_shift :
    Tendsto (fun r : ℕ => ECoupledTrunc 1 r 1 1 0 (2 * Real.pi / 3) (expObs tunedSource))
      atTop (𝓝 0) ∧
    ¬ Tendsto (fun r : ℕ => ECoupledTrunc 1 r 1 1 (-1) (2 * Real.pi / 3) (expObs tunedSource))
      atTop (𝓝 0) := by
  refine ⟨by simpa using tuned_limit 0, fun h => ?_⟩
  have he := tendsto_nhds_unique (tuned_limit (-1)) h
  simp at he

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_165
