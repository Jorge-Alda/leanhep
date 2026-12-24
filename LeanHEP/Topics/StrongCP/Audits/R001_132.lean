import LeanHEP.Topics.StrongCP.Extensions.T001_132

/-!
# Checks on the minimized three-angle energy

For the shifted coordinates in Ai:2020ptm, CPlimits.tex L1641 and L1664–1668,
use the working-copy corrections in reports/audit-Ai-2020ptm.md.
The signed coupling, nonunit scale and fixed nonzero phases test the normalization
and the point of differentiation separately.
-/

open Real
open LeanHEP.Topics.StrongCP.Extensions.T001_96
open LeanHEP.Topics.StrongCP.Extensions.T001_110
open LeanHEP.Topics.StrongCP.Extensions.T001_132

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_132

/-- Here the three mass weights are 4, 8 and 12. The determinant weight is 4. -/
theorem shifted_alignment :
    let E := fun θ : ℝ => ⨅ x, shiftedPotential 2 1 (-(1 / 8)) θ ![1, 2, 3] (fun _ => 1) x
    HasDerivAt E 0 (-3) ∧ HasDerivAt (deriv E) (24 / 17) (-3) := by
  have h := theta_curvature (f := 2) (B := 1) (-(1 / 8)) ![1, 2, 3] (fun _ => 1)
    (by norm_num) (by norm_num) (by intro i; fin_cases i <;> norm_num)
  norm_num [Fin.sum_univ_three, susceptibility, coeff, strength] at h
  exact h

/-- With two zeros the product quotient is 0/0. Constancy gives a separate check
of the curvature. The reciprocal expression with totalized inverses gives 1/2. -/
theorem two_zeros :
    (∀ q, minEnergy ![0, 0, 1] 1 q = -2) ∧
    HasDerivAt (deriv (minEnergy ![0, 0, 1] 1)) 0 0 ∧
    susceptibility ![0, 0, 1] 1 = 0 ∧ inverseSusceptibility ![0, 0, 1] 1 = 1 / 2 := by
  have h (q : ℝ) : minEnergy ![0, 0, 1] 1 q = -2 := by
    rw [minEnergy_massless (by intro i; fin_cases i <;> norm_num)
      (by norm_num) (.inr ⟨0, rfl⟩)]
    norm_num [Fin.sum_univ_three]
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [show minEnergy ![0, 0, 1] 1 = fun _ => -2 from funext h, deriv_const']
    exact hasDerivAt_const _ _
  · norm_num [susceptibility]
  · norm_num [inverseSusceptibility, Fin.sum_univ_three]

/-- At the threshold the smallest weight equals twice the susceptibility.
Increasing only the determinant weight from 1/2 to 1 makes the minimum energy nondifferentiable at π. -/
theorem threshold_crossing :
    susceptibility ![1, 2, 2] (1 / 2) = 1 / 4 ∧
    DifferentiableAt ℝ (minEnergy ![1, 2, 2] (1 / 2)) π ∧
    ¬ DifferentiableAt ℝ (minEnergy ![1, 2, 2] 1) π := by
  have ha : ∀ i : Fin 3, 0 < (![1, 2, 2] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  refine ⟨by norm_num [susceptibility], ?_, ?_⟩
  · rw [differentiableAt_pi ha (by norm_num)]
    exact ⟨0, by norm_num [weight, susceptibility]⟩
  · rw [differentiableAt_pi ha one_pos]
    push Not
    intro j
    fin_cases j <;> norm_num [weight, susceptibility]

end LeanHEP.Topics.StrongCP.Audits.R001_132
