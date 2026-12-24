import LeanHEP.Topics.StrongCP.Extensions.T001_137

/-!
# A half-integral charge and a wrapping window

We test the probability model at unit intensity and a constant captured
fraction of one half. The box width and window length in the second example
sum to more than the circumference. These examples concern Ai:2024cnp#LIMIT-05, cpconservation.tex L606.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

open Filter MeasureTheory ProbabilityTheory Set
open LeanHEP.Topics.StrongCP.Extensions T001_137 T001_128

namespace LeanHEP.Topics.StrongCP.Audits.R001_137

/-- With a unit point mass for the base measure and a constant profile of
one half, the law at unit intensity has mean zero and second moment one
half. It is carried by the half-integers and assigns positive probability
to noninteger values. -/
theorem half_profile :
    let μ : Measure ℝ := Measure.dirac 0
    let p : ℝ → ℝ := fun _ => 1 / 2
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (charFun ν = fun t => (T001_112.phi μ p 1 t : ℂ)) ∧
      (∫ q, q ∂ν) = 0 ∧ (∫ q, q ^ 2 ∂ν) = 1 / 2 ∧
      (∀ᵐ q ∂ν, ∃ z : ℤ, q = z * (1 / 2 : ℝ)) ∧
      ¬ (∀ᵐ q ∂ν, ∃ z : ℤ, q = (z : ℝ)) := by
  dsimp only
  let μ : Measure ℝ := Measure.dirac 0
  let p : ℝ → ℝ := fun _ => 1 / 2
  have hp : Measurable p := measurable_const
  have hu : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ => ⟨by norm_num [p], by norm_num [p]⟩
  obtain ⟨ν, hν, h⟩ := exists_law (μ := μ) hp (by norm_num : (0 : ℝ) ≤ 1)
  let : IsProbabilityMeasure ν := hν
  obtain ⟨_, hm, hs⟩ := law_moments hp (fun _ => by norm_num [p]) h
  refine ⟨ν, hν, h, hm, ?_, ?_, ?_⟩
  · norm_num [p, μ] at hs
    exact hs
  · apply (law_lattice_iff hp (by norm_num : (1 / 2 : ℝ) ≠ 0) h).2
    exact Or.inr (Eventually.of_forall fun _ => ⟨1, by norm_num [p]⟩)
  · rw [law_integer_iff hp hu h]
    norm_num [p, μ]

local instance : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

/-- For circumference four, box width three and window length two, the
squared capture integral is 28/27 on the line and 29/27 on the circle. -/
theorem wrapping_box :
    (∫ x, T001_112.boxFraction 3 2 x ^ 2) = 28 / 27 ∧
    (∫ x, capture (boxDensity 4 3) (arc 4 2) x ^ 2) = 29 / 27 := by
  constructor
  · rw [T001_112.box_integral (by norm_num) (by norm_num)]
    norm_num
  · rw [circle_box_closed (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num

end LeanHEP.Topics.StrongCP.Audits.R001_137
