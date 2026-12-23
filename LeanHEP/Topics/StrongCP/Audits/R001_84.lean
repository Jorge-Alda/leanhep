/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_84

/-! # Witnesses for the two-mode rotor and the integer line

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_84

open RotorBand

/-- At half flux, the same lower energy occurs for opposite signs of the potential.
The corresponding vectors have opposite parity. -/
theorem rotor_opposite_potentials :
    (rotor Real.pi (-2)).mulVec ![1, 1] = (-3 / 4 : ℂ) • ![1, 1] ∧
    parity.mulVec ![1, 1] = ![1, 1] ∧
    (rotor Real.pi 2).mulVec ![1, -1] = (-3 / 4 : ℂ) • ![1, -1] ∧
    parity.mulVec ![1, -1] = -(![1, -1] : Fin 2 → ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [rotor, parity, flux_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- At negative hopping and phase π/3, the upper edge is in the continuous spectrum. -/
theorem upper_edge_negative_hopping :
    let H := hopping 1 (-2) (Real.pi / 3)
    let D := algebraMap ℂ (Line →L[ℂ] Line) 5 - H
    (5 : ℂ) ∈ spectrum ℂ H ∧ Function.Injective D ∧
      D.range.topologicalClosure = ⊤ ∧ ¬ Function.Surjective D := by
  have hedge : (5 : ℂ) ∈ spectrum ℂ (hopping 1 (-2) (Real.pi / 3)) := by
    rw [hopping_spectrum]
    exact ⟨5, by norm_num [Set.mem_Icc], by norm_num⟩
  exact ⟨hedge, continuous_band 1 (-2) (Real.pi / 3) (by norm_num) 5 hedge⟩

/-- With hopping switched off, the single-site state is a nonzero eigenvector. -/
theorem single_site_flat_band :
    ∃ f : Line, f ≠ 0 ∧ hopping 1 0 (Real.pi / 3) f = (1 : ℂ) • f := by
  refine ⟨lp.single 2 (0 : ℤ) (1 : ℂ), ?_, flat_band 1 (Real.pi / 3) _⟩
  intro h
  have hzero := congrArg (fun f : Line => f 0) h
  simp at hzero

end LeanHEP.Topics.StrongCP.Audits.R001_84
