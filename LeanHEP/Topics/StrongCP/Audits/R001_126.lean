import LeanHEP.Topics.StrongCP.Extensions.T001_126

/-! Concrete boundary and coefficient checks for the review of T001-126. -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_126

open Filter Topology
open Extensions.T001_102 Extensions.T001_110 Extensions.T001_126

/-- At A = (0,0,1) and C = 1 the public susceptibility and its guarded form vanish.
The historical reciprocal expression gives one half. -/
theorem massless_corner :
    inverseSusceptibility ![0, 0, 1] 1 = (1 / 2 : ℝ) ∧
    susceptibility ![0, 0, 1] 1 = 0 ∧ guarded ![0, 0, 1] 1 = 0 := by
  have h : susceptibility ![0, 0, 1] 1 = 0 := by norm_num [susceptibility]
  exact ⟨by norm_num [inverseSusceptibility, Fin.sum_univ_three], h, h⟩

/-- At fixed coupling, the positive path through the same corner gives zero. -/
theorem positive_corner_limit :
    Tendsto (fun t : ℝ => susceptibility ![t, t, 1] 1) (𝓝[>] 0) (𝓝 0) := by
  have bounds : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ susceptibility ![t, t, 1] 1 ∧ susceptibility ![t, t, 1] 1 ≤ t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have hpos : ∀ i : Fin 3, 0 < ![t, t, (1 : ℝ)] i := by
      intro i
      fin_cases i <;> simp [ht]
    exact susceptibility_bounds hpos zero_le_one 0
  exact squeeze_zero' (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- The coefficients in the count sum need not be idempotents or mutually annihilating. -/
theorem nonprojectors :
    projL (0 : ℂ) = 1 / 2 ∧ projR (0 : ℂ) = 1 / 2 ∧
    projL (0 : ℂ) ^ 2 ≠ projL (0 : ℂ) ∧ projR (0 : ℂ) ^ 2 ≠ projR (0 : ℂ) ∧
    projL (0 : ℂ) * projR (0 : ℂ) = 1 / 4 := by
  norm_num [projL, projR, smul_eq_mul]

end LeanHEP.Topics.StrongCP.Audits.R001_126
