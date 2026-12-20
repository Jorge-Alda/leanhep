import LeanHEP.Topics.StrongCP.Extensions.T001_93

/-!
# The zero base in the Neumann reduction

The contribution summary for T001-93 and item 3 of its module overview describe the
zero-base convention as `0 ^ m = 0`. The exponent ranges over the integers and may
vanish. We evaluate the finite sum at zero base.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_93

open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_93

/-- At zero base and nonzero Bessel denominator, the quotient sums the coefficients
of precisely the terms with zero shift. -/
theorem localRatio_zero_base {ι : Type*} (s : Finset ι) (B : ι → ℂ) (m : ι → ℤ)
    (d : ℤ) (x₁ x₂ : ℝ) (hd : besselI d (2 * (x₁ + x₂)) ≠ 0) :
    localRatio s B m 0 d x₁ x₂ = ∑ r ∈ s, if m r = 0 then B r else 0 := by
  rw [localRatio_eq_neumann]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hm : m r = 0
  · simp [hm, div_self hd]
  · simp [hm, zero_zpow _ hm]

/-- At order one and equal unit arguments, the unit coefficient at shift zero
survives alongside a term of shift minus one. -/
theorem zero_base_mixed_shifts :
    localRatio Finset.univ (fun _ : Fin 2 => 1) ![0, -1] 0 1 1 1 = 1 := by
  rw [localRatio_zero_base _ _ _ _ _ _ (besselI_pos_int _ (by norm_num)).ne']
  rw [Fin.sum_univ_two]
  norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_93
