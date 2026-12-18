/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_57
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R001-79. Linear cutoffs and the zero-length window

T001-79 studies a rotor extension of the susceptibilities defined in
Ai:2024cnp, `reply_to_recents.tex`, lines 84–92 (DEF-02, DEF-03, CLAIM-03).
The following witnesses test the hypotheses of its half-twist classification
and its fixed-window conclusions.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_79

open Filter Topology
open LeanHEP.Topics.StrongCP.LocalGlobal

/-- At every positive linear slope up to and including the stated threshold,
the floor cutoff grows faster than the square root. It satisfies neither of
the two linear-ratio hypotheses in the fast half-twist theorems. -/
theorem halfTwist_linear_cutoff_gap {m s : ℝ} (hs : 0 < s)
    (hthreshold : s ≤ 1 / (4 * Real.pi * m)) :
    let N := fun β : ℝ => ⌊s * β⌋₊
    Tendsto (fun β => (N β : ℝ) / β) atTop (𝓝 s) ∧
    Tendsto (fun β => (N β : ℝ) / Real.sqrt β) atTop atTop ∧
    ¬ Tendsto (fun β => (N β : ℝ) / β) atTop (𝓝 0) ∧
      ¬ ∃ κ > 1 / (4 * Real.pi * m), ∀ᶠ β in atTop, κ ≤ (N β : ℝ) / β := by
  intro N
  have hlin : Tendsto (fun β => (N β : ℝ) / β) atTop (𝓝 s) :=
    tendsto_nat_floor_mul_div_atTop hs.le
  refine ⟨hlin, ?_, fun hzero => hs.ne' (tendsto_nhds_unique hlin hzero), ?_⟩
  · refine (Filter.Tendsto.pos_mul_atTop hs hlin Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    change (N β : ℝ) / β * Real.sqrt β = (N β : ℝ) / Real.sqrt β
    rw [div_mul_eq_mul_div, div_eq_div_iff hβ.ne' (Real.sqrt_pos.mpr hβ).ne',
      mul_assoc, Real.mul_self_sqrt hβ.le]
  · rintro ⟨κ, hκ, hevent⟩
    exact (hthreshold.trans_lt hκ).not_ge (ge_of_tendsto hlin hevent)

/-- The contact term survives on [0,0] for every variance and every volume.
In particular, changing the cutoff cannot make this window oscillate. -/
theorem localWindow_singleton_contact (c : ℝ) (V : ℝ → ℂ) :
    ∀ β : ℝ, localWindow c (V β) β 0 0 = (c : ℂ) := by
  intro β
  simp [localWindow_eq c (V β) β le_rfl le_rfl]

end LeanHEP.Topics.StrongCP.Audits.R001_79
