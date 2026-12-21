/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_81

/-!
# R-F001-81. A vanishing tail coefficient and a positive finite sum

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_81

open Filter Topology Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_69
open LeanHEP.Topics.StrongCP.Extensions.T001_74
open LeanHEP.Topics.StrongCP.Extensions.T001_81

/-- The slope 4/3 is supercritical at both π/3 and π/2. -/
theorem slope_four_thirds :
    √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 ∧ rho (4 / 3) = 1 / 2 ∧
    0 < rate (cos (π / 3)) (4 / 3) ∧ 0 < rate 0 (4 / 3) := by
  have hs : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [show 1 + (4 / 3 : ℝ) ^ 2 = (5 / 3 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)]
  have hq : rho (4 / 3) = 1 / 2 := by rw [rho, hs]; norm_num
  refine ⟨hs, hq, ?_, ?_⟩ <;>
    simp only [rate, Phi, hs, hq, Real.cos_pi_div_three, one_div, Real.log_inv] <;>
    linarith [Real.log_two_lt_d9]

/-- At θ = π/3 and cutoff M = 3 the leading tail vanishes at slope 4/3.
The finite sum has a positive root but is strictly positive at x = (4/3)M = 4. -/
theorem tail_zero_at_positive_sum :
    tailCoeff (π / 3) 3 (rho (4 / 3)) = 0 ∧
    dirichletSum (π / 3) 3 = -1 ∧
    (∃ x : ℝ, 0 < x ∧ Z (π / 3) 3 x = 0) ∧
    0 < ZReal (π / 3) 3 4 ∧ Z (π / 3) 3 4 ≠ 0 := by
  have h2 : cos (2 * (π / 3)) = -(1 / 2) := by
    rw [cos_two_mul, cos_pi_div_three]
    norm_num
  have h3 : cos (3 * (π / 3)) = -1 := by rw [show 3 * (π / 3) = π by ring, cos_pi]
  have h4 : cos (4 * (π / 3)) = -(1 / 2) := by
    rw [show 4 * (π / 3) = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
  have indices : Finset.Icc 1 (3 : ℕ) = {1, 2, 3} := by decide
  have hD : dirichletSum (π / 3) 3 = -1 := by
    norm_num [dirichletSum, indices, cos_pi_div_three, h2, h3]
  have hrec : ((2 : ℤ) : ℝ) * besselI 2 4 =
      4 / 2 * (besselI (2 - 1) 4 - besselI (2 + 1) 4) := by
    rw [besselI, besselI, besselI, ← sub_div, ← mul_div_assoc, ← mul_div_assoc, coeff_recurrence]
  have hpos : 0 < ZReal (π / 3) 3 4 := by
    have h01 := besselI_succ_lt 0 (by norm_num : (0 : ℝ) < 4)
    have h12 := besselI_succ_lt 1 (by norm_num : (0 : ℝ) < 4)
    have h23 := besselI_succ_lt 2 (by norm_num : (0 : ℝ) < 4)
    norm_num at hrec h01 h12 h23
    norm_num [ZReal, indices, cos_pi_div_three, h2, h3]
    linarith
  refine ⟨?_, hD, Z_exists_pos_zero_of_dirichlet_neg (by rw [hD]; norm_num), hpos, ?_⟩
  · rw [slope_four_thirds.2.1, tailCoeff_eq_trig _ _ (by norm_num) (by norm_num)]
    norm_num [h3, h4, cos_pi_div_three]
  · rw [Z_eq_ofReal]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'

/-- At the same slope and θ = π/2 the even and odd M limits have opposite
imaginary signs. The strict sector cutoff in the insertion is M + 1. -/
theorem parity_limits :
    let P := fun M : ℕ => rightInsertion coupling (π / 2) 1 (M + 1) (4 / 3 * M)
    Tendsto (fun k : ℕ => P (2 * k)) atTop (𝓝 (-5 / 4 + Complex.I * (3 / 4))) ∧
    Tendsto (fun k : ℕ => P (2 * k + 1)) atTop (𝓝 (-5 / 4 - Complex.I * (3 / 16))) := by
  intro P
  obtain ⟨hs, hq, _, hr⟩ := slope_four_thirds
  obtain ⟨_, he, ho, _⟩ := supercritical_pi_div_two_oscillation (by norm_num) hr
  have hre : ((-√(1 + (4 / 3 : ℝ) ^ 2) / (4 / 3) : ℝ) : ℂ) = -5 / 4 := by
    rw [hs]
    norm_num
  have heven : ((1 / (2 * (4 / 3) * rho (4 / 3)) : ℝ) : ℂ) = 3 / 4 := by
    rw [hq]
    norm_num
  have hodd : ((rho (4 / 3) / (2 * (4 / 3)) : ℝ) : ℂ) = 3 / 16 := by
    rw [hq]
    norm_num
  rw [hre, heven] at he
  rw [hre, hodd] at ho
  exact ⟨he, ho⟩

end LeanHEP.Topics.StrongCP.Audits.R_F001_81
