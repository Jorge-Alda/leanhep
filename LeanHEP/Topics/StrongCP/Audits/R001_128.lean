import LeanHEP.Topics.StrongCP.Extensions.T001_128

/-! Concrete circle and finite-coupling checks for the review of T001-128. -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_128

open Real MeasureTheory ChiralVacuumClassification
open Extensions.T001_128

local instance : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

/-- At unit intensity, circle length four and window length two, a box of width
two is at the no-wrap threshold. A box of width four wraps around the circle. -/
theorem box_threshold_and_wrap :
    2 * (∫ x, capture (boxDensity 4 2) (arc 4 2) x ^ 2) / 2 = 4 / 3 ∧
    2 * (∫ x, capture (boxDensity 4 4) (arc 4 2) x ^ 2) / 2 = 1 ∧
    2 * (∫ x, Extensions.T001_112.boxFraction 4 2 x ^ 2) / 2 = 5 / 6 := by
  constructor
  · have hc := circle_box_moment (L := 4) 1 (w := 2) (l := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hl := box_moment_equal 1 (w := 2) (by norm_num)
    simpa using hc.trans hl
  constructor
  · have h := (circle_box_wraps (L := 4) (κ := 1) (l := 2)
      (by norm_num) (by norm_num) (by norm_num)).2.1
    norm_num at h ⊢
    exact h
  · have h := (box_moment 1 (w := 4) (l := 2) (by norm_num) (by norm_num)).1 (by norm_num)
    norm_num at h ⊢
    exact h

/-- For (a,b,c) = (12,15,20), some global minimizer has error twelve at π.
Every global minimizer at π−e has error at least six for 0 < e ≤ 3/40. -/
theorem finite_coupling_gap :
    (∃ u v, IsGlobalMinimizer (reducedPotential 12 15 20 π) u v ∧
      |12 * sin u - largeLambdaSineFormula 12 15 π| = 12) ∧
    ∀ e u v : ℝ, 0 < e → e ≤ 3 / 40 →
      IsGlobalMinimizer (reducedPotential 12 15 20 (π - e)) u v →
      6 ≤ |12 * sin u - largeLambdaSineFormula 12 15 (π - e)| := by
  have h := right_triangle_error (a := 12) (b := 15) (c := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  constructor
  · obtain ⟨u, v, hm⟩ := ordering_insufficient.2
    exact ⟨u, v, hm, h.2.2.1 u v hm⟩
  · intro e u v he he' hm
    have bound := h.2.2.2 e u v he (by norm_num; exact he') hm
    norm_num at bound
    exact bound

end LeanHEP.Topics.StrongCP.Audits.R001_128
