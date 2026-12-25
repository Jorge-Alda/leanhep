import LeanHEP.Topics.StrongCP.Extensions.T001_145

/-!
Independent checks for R001-145 on the square overlap model.
Ai:2020ptm#LIMIT-03 and Ai:2024cnp#LIMIT-05 discuss the boundary contribution.
The examples here fix the width and intensity at one.

@philip-soerensen-physics | GPT-6.3-Astra | ultra
-/

open Filter MeasureTheory ProbabilityTheory Topology Set
open LeanHEP.Topics.StrongCP.Extensions
open LeanHEP.Topics.StrongCP.Extensions.T001_145

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_145

/-- For every real side length l ≥ 1 a realizing probability exists. Its mass
on the integers is exp(−8l), strictly between zero and one. -/
theorem square_law (l : ℝ) (hl : 1 ≤ l) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (charFun ν = fun t => (T001_112.phi volume (cubeFraction 2 1 l) 1 t : ℂ)) ∧
      ν.real (range ((↑) : ℤ → ℝ)) = Real.exp (-(8*l)) ∧
      ν.real (range ((↑) : ℤ → ℝ)) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨ν, hν, h⟩ := cube_exists_law 2 one_pos hl zero_le_one
  refine ⟨ν, hν, h, ?_⟩
  rw [cube_integer_mass 2 one_pos hl h,
    show -(2 * (1 : ℝ) * ((l + 1)^2 - (l - 1)^2)) = -(8*l) by ring]
  exact ⟨rfl, Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩

/-- On the same squares the integer mass and full-turn transform tend to zero.
The negative log transform divided by the area also tends to zero. -/
theorem square_limits :
    let Z := fun l : ℝ => T001_112.phi volume (cubeFraction 2 1 l) 1 (2 * Real.pi)
    Tendsto (fun l : ℝ => Real.exp (-(8*l))) atTop (𝓝 0) ∧
    Tendsto Z atTop (𝓝 0) ∧
    Tendsto (fun l : ℝ => -Real.log (Z l) / l^2) atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℝ => 8*l) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 8) tendsto_id
  refine ⟨Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht),
    cube_full_turn_limit (n := 1) one_pos one_pos one_pos, ?_⟩
  simpa only [Real.cos_two_pi, sub_self, mul_zero] using
    cube_intensive_limit 2 one_pos 1 (2*Real.pi)

end LeanHEP.Topics.StrongCP.Audits.R001_145
