/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Audits.R001_72

/-!
# R-F001-72. A growing cutoff at half twist and a finite endpoint check

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_72

open Filter Topology
open LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.LocalGlobal LeanHEP.Topics.StrongCP.LocalGlobalLimits
open LeanHEP.Topics.StrongCP.RotorJointScaling
open LeanHEP.Topics.StrongCP.Audits.R001_72
open LeanHEP LeanHEP.Topics.StrongCP

/-- With mass one, zero shift and half twist, take three times the integer part of
the fourth root of β. The cutoff tends to infinity and the denominator is eventually
nonzero. The local interval [0, 2] includes the contact point at its left endpoint. -/
theorem growing_half_twist :
    Tendsto regularPath atTop atTop ∧
    (∀ᶠ β : ℝ in atTop, cutoffMoment (sectorWindow (regularPath β)) 0
      (2 * Real.pi * 1 / β) 0 (1 / 2) ≠ 0) ∧
    Tendsto (fun β => globalSusc (rotorContactSusceptibility 1)
      (cutoffVar (sectorWindow (regularPath β)) 1 0 (1 / 2) β) β) atTop (𝓝 0) ∧
    Tendsto (fun β => localWindow (rotorContactSusceptibility 1)
      (cutoffVar (sectorWindow (regularPath β)) 1 0 (1 / 2) β) β 0 2) atTop
      (𝓝 (rotorContactSusceptibility 1 : ℂ)) := by
  obtain ⟨_, _, hlarge, hcubic⟩ := unbounded_regular_cutoff
  have hsmall : Tendsto (fun β : ℝ => 1 / β) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨hlarge, joint_slow_half_integer one_pos regularPath ?_ le_rfl (by norm_num)⟩
  simpa only [add_div, add_zero] using hcubic.add hsmall

/-- For f(u) = u, β = 4 and N = 2, the normalized sum samples 0 and 1/2.
Including the right endpoint 1 would change the value from 1/4 to 3/4. -/
theorem left_endpoint_sum :
    (Real.sqrt 4)⁻¹ * (∑ k ∈ Finset.range 2, (k : ℝ) / Real.sqrt 4) = 1 / 4 ∧
    (Real.sqrt 4)⁻¹ * (∑ k ∈ Finset.range 3, (k : ℝ) / Real.sqrt 4) = 3 / 4 := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [h, Finset.sum_range_succ]

end LeanHEP.Topics.StrongCP.Audits.R_F001_72
