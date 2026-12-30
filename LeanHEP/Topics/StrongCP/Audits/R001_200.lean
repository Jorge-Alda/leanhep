import LeanHEP.Topics.StrongCP.Extensions.T001_200

/-!
# Two-flavour phase allocation at a finite angle

Independent review of T001-200. The linear allocation in Ai:2024cnp#EQ-105
and the real condensate of #CLAIM-139 enter the comparison below
(cpconservation.tex, lines 1164–1169).
Signed by @arossia94 | model gpt-6.2-astra | effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_200

open LeanHEP.Topics.StrongCP.Extensions.T001_198
open LeanHEP.Topics.StrongCP.Extensions.T001_200
open Filter Set Topology

/-- At masses one and two, the linear split of π/2 leaves a negative sine residual. -/
theorem linear_split_residual_at_half_pi :
    let u := linAlphaU 1 2 (Real.pi / 2)
    let d := linAlphaD 1 2 (Real.pi / 2)
    u = Real.pi / 3 ∧ d = Real.pi / 6 ∧
      isovectorSinResidual 1 2 u d = Real.sqrt 3 / 2 - 1 ∧
      isovectorSinResidual 1 2 u d < 0 := by
  dsimp only
  have hu : linAlphaU 1 2 (Real.pi / 2) = Real.pi / 3 := by unfold linAlphaU; ring
  have hd : linAlphaD 1 2 (Real.pi / 2) = Real.pi / 6 := by unfold linAlphaD; ring
  rw [hu, hd]
  norm_num [isovectorSinResidual, Real.sin_pi_div_three, Real.sin_pi_div_six]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- For the exact split at the same masses and angle, take f = B = c = 1.
The neutral-pion derivative vanishes and the singlet derivative is positive. -/
theorem exact_split_tadpoles_at_half_pi :
    let u := exactAlphaU 1 2 (Real.pi / 2)
    let d := exactAlphaD 1 2 (Real.pi / 2)
    let p := claim139Params 1 1 1 1 2 u d
    deriv (fun z : ℝ => chiralPotential p 0 0 z 0) 0 = 0 ∧
      deriv (fun z : ℝ => chiralPotential p 0 0 0 z) 0 = 4 / Real.sqrt 5 ∧
      0 < 4 / Real.sqrt 5 := by
  have ht : Real.pi / 2 ∈ Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := claim139_real_condensate_comparison (f := 1) (B := 1) (c := 1)
    (m_u := 1) (m_d := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  obtain ⟨_, _, _, _, _, hF, _, _, _⟩ :=
    sin_cos_exactAlpha (m_u := 1) (m_d := 2) (by norm_num) (by norm_num) ht
  dsimp only
  refine ⟨?_, ?_, by positivity⟩
  · rw [h.1, hF, mul_zero]
  · rw [h.2.2.2.2.2.2.1]
    norm_num [exactIsoscalarCoeff, vacuumRadius, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring

/-- At π the totalised tangent gives a different value from the left-hand
limit. The resulting pair has a nonzero residual even though its radius is positive. -/
theorem unequal_mass_endpoint :
    Tendsto (exactAlphaU 1 2) (𝓝[<] Real.pi) (𝓝 Real.pi) ∧
      exactAlphaU 1 2 Real.pi = Real.pi / 2 ∧
      vacuumRadius 1 2 Real.pi = 1 ∧
      isovectorSinResidual 1 2 (exactAlphaU 1 2 Real.pi) (exactAlphaD 1 2 Real.pi) = -1 := by
  refine ⟨(tendsto_exactAlphaU_pi_left (m_u := 1) (m_d := 2)
    (by norm_num) (by norm_num)).2.2 (by norm_num), ?_⟩
  norm_num [exactAlphaU, exactAlphaD, Real.tan_pi_div_two, vacuumRadius,
    Real.cos_pi, isovectorSinResidual, Real.sin_pi_div_two]

end LeanHEP.Topics.StrongCP.Audits.R001_200
