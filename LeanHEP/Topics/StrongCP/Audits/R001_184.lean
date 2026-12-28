import LeanHEP.Topics.StrongCP.Extensions.T001_184

namespace LeanHEP.Topics.StrongCP.Audits.R001_184

open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_184

/-- At the two representatives of the boundary holonomy the exterior sum
runs over the same half-integer lattice. -/
theorem extFactor_neg_pi (W : PlaquetteWeight) (M : ℕ) (g : ℝ) :
    extFactor W M g (-Real.pi) = extFactor W M g Real.pi := by
  unfold extFactor
  conv_rhs => rw [← Equiv.tsum_eq (Equiv.addRight (1 : ℤ))]
  refine tsum_congr fun n => ?_
  have hshift : (n : ℝ) - -Real.pi / (2 * Real.pi) =
      ((n + 1 : ℤ) : ℝ) - Real.pi / (2 * Real.pi) := by
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  change _ = Complex.exp (Complex.I * (g : ℂ) *
    ((((n + 1 : ℤ) : ℝ) - Real.pi / (2 * Real.pi) : ℝ) : ℂ)) *
    (rho W M (((n + 1 : ℤ) : ℝ) - Real.pi / (2 * Real.pi)) : ℂ)
  rw [hshift]

/-- At g = φ = π, with two window plaquettes and one exterior plaquette,
the unnormalized weight has a real exponential fit and a nonzero entry.
Its sector sum vanishes, and Lean's normalized function is zero everywhere. -/
theorem oneExterior_zeroWindowSum (W : PlaquetteWeight) :
    extFactor W 1 Real.pi Real.pi ≠ 0 ∧
    HasRealExpConditionalForm W 2 Real.pi
      (condWeightUnrestricted W 2 1 Real.pi Real.pi) Real.pi ∧
    condWeightUnrestricted W 2 1 Real.pi Real.pi 0 ≠ 0 ∧
    (∑' n : ℤ, condWeightUnrestricted W 2 1 Real.pi Real.pi n) = 0 ∧
    ∀ n : ℤ, normCondUnrestricted W 2 1 Real.pi Real.pi n = 0 := by
  have hext := extFactor_one_ne_zero W Real.pi
    (show -Real.pi < Real.pi by linarith [Real.pi_pos]) le_rfl
  have hhalf : cosetCharge Real.pi 0 = 1 / 2 := by
    simp only [cosetCharge, Int.cast_zero, zero_add]
    field_simp [Real.pi_ne_zero]
  have hsite : 0 < rho W 2 (cosetCharge Real.pi 0) := by
    apply rho_pos_of_abs_lt W (by decide)
    rw [hhalf]
    norm_num
  have hden : (∑' n : ℤ, condWeightUnrestricted W 2 1 Real.pi Real.pi n) = 0 := by
    rw [tsum_condWeightUnrestricted W (by decide) (by decide),
      extFactor_neg_pi, extFactor_pi_pi_eq_zero W (M2 := 2) (by decide), mul_zero]
  refine ⟨hext, part1_hasRealExpConditionalForm W 2 (by decide) _ _ hext, ?_, hden, ?_⟩
  · rw [condWeightUnrestricted_eq W 2 (by decide)]
    exact mul_ne_zero (mul_ne_zero hext (by exact_mod_cast hsite.ne')) (Complex.exp_ne_zero _)
  · intro n
    rw [normCondUnrestricted, hden, div_zero]

end LeanHEP.Topics.StrongCP.Audits.R001_184
