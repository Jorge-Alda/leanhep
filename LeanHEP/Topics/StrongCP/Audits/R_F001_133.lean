import LeanHEP.Topics.StrongCP.Extensions.T001_133

/-!
# Marked rows on two sites

For Ai:2020ptm#ASSUMP-02 (CPlimits.tex L1125–1131), we evaluate the
centre sums with counting measure. The two profiles have disjoint support
and the same marked moment. For one centre of each species the off-diagonal
sum retains half of the full sum.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

open MeasureTheory LeanHEP.Topics.StrongCP.Extensions.T001_133

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_133

/-- At volume two and unit weights and mass factors, each row has marked
moment two. With the insertion on the first centre the four ordered pairs
contribute four in total, of which two come from distinct centres. -/
theorem two_site_marked_pairs :
    let f : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0
    let g : Fin 2 → ℝ := fun i => if i = 1 then 2 else 0
    moment Measure.count 2 1 1 f 2 ∧ moment Measure.count 2 1 1 g 2 ∧
      (∀ i, f i * g i = 0) ∧
      (∑ i : Fin 2, ∑ _j : Fin 2, f i) = 4 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, if i ≠ j then f i else 0) = 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [moment, integral_count, Fin.sum_univ_two]
  · norm_num [moment, integral_count, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

end LeanHEP.Topics.StrongCP.Audits.R_F001_133
