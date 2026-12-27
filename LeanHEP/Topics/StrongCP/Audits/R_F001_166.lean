import LeanHEP.Topics.StrongCP.Extensions.T001_166

/-!
# Leading coefficients after cancellation in the open rotor

The five coefficients below allow the ground pair to cancel at γ = π.
Changing just the coefficient at mode 2 then switches the next pair
between a nonzero contribution and exact cancellation.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_166

open LeanHEP.Topics.StrongCP.Extensions.T001_166 Filter Topology

noncomputable section

def overlap (a d : ℂ) (n : ℤ) : ℂ :=
  if n = -1 then 1 else if n = 0 then a else if n = 1 then -2 else
  if n = 2 then d else if n = 3 then 1 else 0

lemma overlap_summable (a d : ℂ) : Summable (fun n : ℤ => ‖overlap a d n‖) := by
  apply summable_of_ne_finset_zero (s := {-1, 0, 1, 2, 3})
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  simp [overlap, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]

/-- At γ = π/2 the zero ground coefficient leaves the signed mode-1 coefficient. -/
theorem interior_limit {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun T : ℕ => ZOpen β (Real.pi / 2) (overlap 0 2) T /
      (rotorEig β (Real.pi / 2) 1 : ℂ) ^ T) atTop (𝓝 (-2)) := by
  have h := tendsto_ZOpen_subleading_of_vanishing_ground hβ
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) (overlap_summable 0 2)
    (by norm_num [overlap])
  norm_num [overlap] at h ⊢
  exact h

/-- At γ = π the weights 2 and −2 cancel. The next pair contributes 1 + d. -/
theorem paired_limit {β : ℝ} (hβ : 0 < β) (d : ℂ) :
    Tendsto (fun T : ℕ => ZOpen β Real.pi (overlap 2 d) T /
      (rotorEig β Real.pi (-1) : ℂ) ^ T) atTop (𝓝 (1 + d)) := by
  have h := tendsto_ZOpen_subleading_pi hβ (overlap_summable 2 d) (by norm_num [overlap])
  norm_num [overlap] at h ⊢
  exact h

/-- Both pairs cancel when d = −1, leaving a nonzero amplitude even at T = 0. -/
theorem surviving_mode {β : ℝ} (hβ : 0 < β) (T : ℕ) :
    ZOpen β Real.pi (overlap 2 (-1)) T = (rotorEig β Real.pi 3 : ℂ) ^ T ∧
    ZOpen β Real.pi (overlap 2 (-1)) T ≠ 0 := by
  have h01 : rotorEig β Real.pi 1 = rotorEig β Real.pi 0 := by
    simpa using rotorEig_pi_symm β 0
  have h12 : rotorEig β Real.pi 2 = rotorEig β Real.pi (-1) := by
    convert rotorEig_pi_symm β (-1) using 1
    norm_num
  have heq : ZOpen β Real.pi (overlap 2 (-1)) T = (rotorEig β Real.pi 3 : ℂ) ^ T := by
    unfold ZOpen
    rw [tsum_eq_sum (s := ({-1, 0, 1, 2, 3} : Finset ℤ))]
    · norm_num [Finset.sum_insert, overlap, h01, h12]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [overlap, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (rotorEig_pos hβ Real.pi 3).ne')

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_166
