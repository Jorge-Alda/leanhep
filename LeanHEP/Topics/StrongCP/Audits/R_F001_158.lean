import LeanHEP.Topics.StrongCP.Audits.R001_158

/-!
# Review of the Hessian scope corrections in F001-158

We check the lower bound used in the eigenvector estimate for two unequal
weights. We also evaluate the scope of the second-variation result at a global
minimum distinct from the configurations in the classification at π.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_158

open Real
open LeanHEP.Topics.StrongCP.Extensions.T001_151
open LeanHEP.Topics.StrongCP.Extensions.T001_158

/-- For weights (1,5) and coupling 2, the positive lower bound is strictly
smaller than the separation between the common Rayleigh quotient and the
second eigenvalue. This separation is bounded by the spectral gap. -/
theorem strict_lower_bound_at_unequal_weights :
    let A : Fin 2 → ℝ := ![1, 5]
    let μ := meanWeight A + 2 * 2
    let g := 2 * 2 - (A 1 - meanWeight A)
    g = 2 ∧ g < μ - hessianEigDesc A 2 1 ∧
      μ - hessianEigDesc A 2 1 ≤ hessianEigDesc A 2 0 - hessianEigDesc A 2 1 := by
  let A : Fin 2 → ℝ := ![1, 5]
  have hmean : meanWeight A = 3 := by norm_num [meanWeight, A, Fin.sum_univ_two]
  have hmono : Monotone A := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    change (1 : ℝ) ≤ 5
    norm_num
  have hc : (0 : ℝ) ≤ 2 := by norm_num
  have htop := (hessian_common_eigenvector_stability (by decide : 2 ≤ 2) hmono hc).1.1
  change 0 ≤ hessianEigDesc A 2 0 - (meanWeight A + (2 : ℝ) * 2) at htop
  have hbottom := (hessian_min_eigenvalue_bounds (by decide : 2 ≤ 2) hmono hc).2.trans
    (min_le_right _ _)
  change hessianEigDesc A 2 1 ≤ (1 : ℝ) + 2 at hbottom
  change 2 * 2 - (5 - meanWeight A) = 2 ∧
    2 * 2 - (5 - meanWeight A) < meanWeight A + 2 * 2 - hessianEigDesc A 2 1 ∧
    meanWeight A + 2 * 2 - hessianEigDesc A 2 1 ≤ hessianEigDesc A 2 0 - hessianEigDesc A 2 1
  rw [hmean] at htop ⊢
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- In the two-coordinate cosine model with all coefficients equal to one,
there is a global minimizer at t = π away from the origin and both axis vertices.
Every directional second variation there is nonnegative. -/
theorem second_variation_away_from_vertices :
    let A : Fin 2 → ℝ := fun _ => 1
    ∃ x, (∀ y, V true A 1 π x ≤ V true A 1 π y) ∧ x ≠ 0 ∧
      (∀ j, x ≠ π • axis j) ∧ ∀ v, 0 ≤ second true A 1 π x v := by
  obtain ⟨x, hmin, hzero, haxis⟩ := R001_158.minimum_below_origin_and_vertices
  exact ⟨x, hmin, fun hx => (lt_irrefl _) (hx ▸ hzero),
    fun j hx => (lt_irrefl _) (hx ▸ haxis j),
    fun v => secondVariation_nonneg_gen _ _ _ _ _ v hmin⟩

end LeanHEP.Topics.StrongCP.Audits.R_F001_158
