import LeanHEP.Topics.StrongCP.Extensions.T001_81

/-! # Two zero behaviours with the same positive Dirichlet sum at π/3 -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_81

open Filter Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_74
open LeanHEP.Topics.StrongCP.Extensions.T001_81

/-- At cutoff two the cosine weights give I₀ + I₁ − I₂, strictly positive for x > 0.
At the same angle, all sufficiently large multiples of six have the same Dirichlet
sum and at least two distinct positive zeros. -/
theorem pi_div_three_same_dirichlet :
    (dirichletSum (π / 3) 2 = 1 ∧ ∀ x : ℝ, 0 < x → Z (π / 3) 2 x ≠ 0) ∧
    ∀ᶠ k : ℕ in atTop, dirichletSum (π / 3) (6*k) = 1 ∧
      ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
        Z (π / 3) (6*k) x₁ = 0 ∧ Z (π / 3) (6*k) x₂ = 0 := by
  have indices : Finset.Icc 1 (2 : ℕ) = {1, 2} := by decide
  have hcos : Real.cos (2 * (π / 3)) = -(1 / 2) := by
    rw [Real.cos_two_mul, Real.cos_pi_div_three]
    norm_num
  constructor
  · constructor
    · norm_num [dirichletSum, indices, Real.cos_pi_div_three, hcos]
    · intro x hx
      rw [Z_eq_ofReal]
      apply Complex.ofReal_ne_zero.mpr
      apply ne_of_gt
      have horders := besselI_succ_lt 1 hx
      norm_num at horders
      norm_num [ZReal, indices, hcos, Real.cos_pi_div_three]
      linarith [besselI_zero_pos x]
  · filter_upwards [Z_pi_div_three_pos_dirichlet_two_zeros.2] with k hk
    exact ⟨Z_pi_div_three_pos_dirichlet_two_zeros.1 k, hk⟩

end LeanHEP.Topics.StrongCP.Audits.R001_81
