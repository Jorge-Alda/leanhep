import LeanHEP.Topics.StrongCP.Extensions.T001_158

/-!
# Review of the Hessian statements in T001-158

For the diagonal models linked to Ai:2025quf#EQ-12, we test the quantity used
in the eigenvector estimate and the configurations covered by the Hessian
classification at π.

@arossia94 | gpt-6.2-astra | ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_158

open Real
open LeanHEP.Topics.StrongCP.Extensions.T001_151
open LeanHEP.Topics.StrongCP.Extensions.T001_158

/-- At weights (1,3) and coupling 1 the lower bound used in the stability
theorem is 1, while the two ordered eigenvalues are at least 2 apart. -/
theorem stability_bound_below_eigenvalue_gap :
    let A : Fin 2 → ℝ := ![1, 3]
    2 * (1 : ℝ) - (A 1 - meanWeight A) = 1 ∧
      2 ≤ hessianEigDesc A 1 0 - hessianEigDesc A 1 1 := by
  let A : Fin 2 → ℝ := ![1, 3]
  change 2 * (1 : ℝ) - (A 1 - meanWeight A) = 1 ∧
    2 ≤ hessianEigDesc A 1 0 - hessianEigDesc A 1 1
  have hmono : Monotone A := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    change (1 : ℝ) ≤ 3
    norm_num
  have htop : (4 : ℝ) ≤ hessianEigDesc A 1 0 := by
    have h := le_trans (le_max_right _ _)
      (hessian_max_eigenvalue_bounds (by decide : 0 < 2) A (by norm_num : (0 : ℝ) ≤ 1)).1
    norm_num [A, Fin.sum_univ_two] at h ⊢
    exact h
  have hbottom : hessianEigDesc A 1 1 ≤ 2 := by
    have h := le_trans (hessian_min_eigenvalue_bounds (by decide : 2 ≤ 2) hmono
      (by norm_num : (0 : ℝ) ≤ 1)).2 (min_le_right _ _)
    change hessianEigDesc A 1 1 ≤ (1 : ℝ) + 1 at h
    linarith
  exact ⟨by norm_num [A, meanWeight, Fin.sum_univ_two], by linarith⟩

/-- In the two-coordinate cosine model with all coefficients equal to 1, a
trial at (π/3,π/3) has lower energy than the origin and either axis vertex.
A global minimum exists and its energy is strictly below all three values. -/
theorem minimum_below_origin_and_vertices :
    let A : Fin 2 → ℝ := fun _ => 1
    ∃ x, (∀ y, V true A 1 π x ≤ V true A 1 π y) ∧
      V true A 1 π x < V true A 1 π 0 ∧
      ∀ j, V true A 1 π x < V true A 1 π (π • axis j) := by
  let A : Fin 2 → ℝ := fun _ => 1
  let trial : Fin 2 → ℝ := fun _ => π / 3
  obtain ⟨x, hx⟩ := minimum (0 : Fin 2) true A 1 π (Or.inl rfl)
  have htrial : V true A 1 π trial = -(3 / 2 : ℝ) := by
    simp only [V, term, Fin.sum_univ_two, A, trial, ite_true, one_mul]
    rw [show π - (π / 3 + π / 3) = π / 3 by ring, Real.cos_pi_div_three]
    norm_num
  have hxval := (hx trial).trans_eq htrial
  refine ⟨x, hx, ?_, ?_⟩
  · apply lt_of_le_of_lt hxval
    rw [V_true_zero_pi]
    norm_num [Fin.sum_univ_two, A]
  · intro j
    apply lt_of_le_of_lt hxval
    rw [V_true_vertex]
    norm_num [Fin.sum_univ_two, A]

end LeanHEP.Topics.StrongCP.Audits.R001_158
