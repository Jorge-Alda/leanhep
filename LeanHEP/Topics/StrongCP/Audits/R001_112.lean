import LeanHEP.Topics.StrongCP.Extensions.T001_112

/-!
# Fractional charge and finite windows

We test the finite-measure criterion for a fractional charge in
Ai:2024cnp#LIMIT-05 and the two window regimes in Ai:2020ptm#LIMIT-03.
-/

open MeasureTheory
open LeanHEP.Topics.StrongCP.Extensions.T001_112

namespace LeanHEP.Topics.StrongCP.Audits.R001_112

/-- A unit point mass with captured fraction one half and unit intensity
gives a characteristic function with curvature −1/2 at zero and value
exp(−4) at one full turn. -/
theorem half_capture :
    let F := phi (Measure.dirac (0 : ℝ)) (fun _ => 1/2) 1
    HasDerivAt (deriv F) (-(1/2)) 0 ∧ F (2 * Real.pi) = Real.exp (-4) := by
  dsimp only
  constructor
  · have h := (phi_moments (Measure.dirac (0 : ℝ)) (fun _ => 1/2) 1
      measurable_const (fun _ => by norm_num)).2
    norm_num at h
    exact h
  · have h : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    norm_num [phi, h, Real.cos_pi]

/-- At fixed profile width two, the full-line squared overlap per unit
window length takes the values 5/12, 2/3 and 5/6 at lengths 1, 2 and 4. -/
theorem three_windows :
    (∫ x, boxFraction 2 1 x ^ 2) / 1 = 5/12 ∧
    (∫ x, boxFraction 2 2 x ^ 2) / 2 = 2/3 ∧
    (∫ x, boxFraction 2 4 x ^ 2) / 4 = 5/6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [box_small (w := 2) (L := 1) (by norm_num) (by norm_num)]
    norm_num
  · rw [box_small (w := 2) (L := 2) (by norm_num) (by norm_num)]
    norm_num
  · rw [box_large (w := 2) (L := 4) (by norm_num) (by norm_num)]
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_112
