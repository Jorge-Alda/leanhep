import LeanHEP.Topics.StrongCP.Extensions.T001_111

/-!
# Vanishing total weight and a finite exclusion distance

We test the weighted average and the pair exclusion in the finite models
associated with Ai:2020ptm#ASSUMP-02 (CPlimits.tex L1125–1131).
-/

open MeasureTheory
open LeanHEP.Topics.StrongCP.Extensions.T001_111

namespace LeanHEP.Topics.StrongCP.Audits.R001_111

/-- On two counting atoms the weights 1 and −1 sum to zero. An insertion
supported on the first atom has weighted integral one, whereas every
constant insertion has weighted integral zero. -/
theorem cancelling_weights :
    let w : Fin 2 → ℂ := ![1, -1]
    let h : Fin 2 → ℂ := ![1, 0]
    let μ : Measure (Fin 2) := Measure.count
    (∫ x, w x ∂μ) = 0 ∧ (∫ x, w x * h x ∂μ) = 1 ∧
      ∀ m : ℂ, (∫ x, w x * m ∂μ) = 0 := by
  dsimp only
  norm_num [integral_count, Fin.sum_univ_two]

/-- At separation one half the unit-square pair retains mass one quarter.
The change relative to the full integral, divided by 2!, is −3/8. -/
theorem half_separation :
    (∫ _z in {z : ℝ × ℝ | 1/2 ≤ dist z.1 z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) = 1/4 ∧
    ((∫ _z in {z : ℝ × ℝ | 1/2 ≤ dist z.1 z.2}, (1 : ℝ) ∂unitCentres.prod unitCentres) -
      (∫ _z, (1 : ℝ) ∂unitCentres.prod unitCentres)) / 2 = -3/8 := by
  constructor
  · rw [separated_pair (by norm_num) (by norm_num)]
    norm_num
  · rw [excluded_pair_correction (by norm_num) (by norm_num)]
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_111
