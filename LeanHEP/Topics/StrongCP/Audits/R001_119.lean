import LeanHEP.Topics.StrongCP.Extensions.T001_119

/-!
# Denominator control and cancellation in the fixed-sector quotient

We test the finite-window estimates of T001-119 at positive interior and
exterior scales. The examples concern the estimates associated with
Ai:2020ptm#EQ-17 (CPlimits.tex L2050–2079).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_119

open LeanHEP.Topics.StrongCP.Extensions.T001_119
open LeanHEP.Topics.StrongCP.Extensions.T001_93 (localRatio)

/-- At a = 1, b = 64, M = 3 and d = 1 the retained denominator is at
least one half. The two opposite shifts cancel in the flattened quotient. -/
theorem finite_window_example :
    (1 / 2 : ℝ) ≤ retained true 1 64 3 1 0 ∧
    approxRatio false (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 1 1 64 3 = 0 ∧
    localRatio (Finset.univ : Finset (Fin 2)) ![1, -1] ![-1, 1] 1 1 1 64 = 1 / 65 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (retained_bounds true (a := 1) (b := 64) (by norm_num) (by norm_num) 3 1 0).1
    norm_num [cost, tailCost, indexCost] at h
    exact h
  · norm_num [approxRatio, retained, Fin.sum_univ_two, flat_reflection]
  · have h := (cancelling_shifts (a := 1) (b := 64) (by norm_num) (by norm_num) 3 1).2
    convert h using 1
    norm_num

/-- At the threshold of the flattened error estimate its denominator
lower bound is zero, while the actual normalized denominator is positive. -/
theorem threshold_example :
    1 - cost false 1 64 1 1 0 = 0 ∧ 0 < retained false 1 64 1 1 0 := by
  exact ⟨by norm_num [cost, tailCost], denominator_pos false (by norm_num) (by norm_num) 1 1⟩

end LeanHEP.Topics.StrongCP.Audits.R001_119
