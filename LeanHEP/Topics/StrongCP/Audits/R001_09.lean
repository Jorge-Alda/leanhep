/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.OrderOfLimits

/-! # Limit-order checks for the winding density (R001-09) -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_09

open Filter
open scoped Topology

/-- The negative-integer tail in Ai:2024cnp#CLAIM-01 complements the natural-winding
theorem. Sending volume to infinity first gives zero for every fixed signed winding. -/
theorem negative_winding_volume_first :
    IteratedLimit (fun (n : ℤ) (Ω : ℝ) => (n : ℝ) / Ω) atBot atTop (0 : ℝ) := by
  refine ⟨fun _ => 0, Eventually.of_forall fun n => ?_, tendsto_const_nhds⟩
  exact tendsto_id.const_div_atTop (n : ℝ)

/-- At any fixed positive volume, taking winding to positive infinity gives divergence. -/
theorem winding_first_diverges {Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (fun n : ℕ => (n : ℝ) / Ω) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const hΩ

/-- Along the positive diagonal Ω = n the density is one, ruling out joint convergence
to the volume-first value. -/
theorem winding_density_not_jointly_zero :
    ¬ Tendsto (fun p : ℕ × ℝ => (p.1 : ℝ) / p.2)
      ((atTop : Filter ℕ) ×ˢ (atTop : Filter ℝ)) (𝓝 0) := by
  intro h
  have hdiag : Tendsto (fun n : ℕ => (n, (n : ℝ))) atTop (atTop ×ˢ atTop) :=
    tendsto_id.prodMk tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [ne_of_gt hn]
  exact one_ne_zero (tendsto_nhds_unique hone (h.comp hdiag))

end LeanHEP.Topics.StrongCP.Audits.R001_09
