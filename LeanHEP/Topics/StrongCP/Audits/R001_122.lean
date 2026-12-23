import LeanHEP.Topics.StrongCP.Extensions.T001_122

/-!
# Shrinking a window at a rotor contact

We integrate the periodic velocity cutoff from the insertion time to the
right endpoint of a window of width `w`. For positive mass and period, we
compare the two orders in which the width can tend to zero from above and the
cutoff can tend to infinity. We also evaluate the two limiting position
covariances at the midpoint for unit mass and period.

Ai:2025quf#EQ-01 and #EQ-02, clearingcomment.tex, lines 150–153 and 161–164.
Signed by arossia94 / gpt-6.2-astra / ultra.
-/

open Filter MeasureTheory Topology

namespace LeanHEP.Topics.StrongCP.Audits.R001_122

open Extensions.T001_120 Extensions.T001_122

noncomputable section

def rightWindow (m β d u : ℝ) (N : ℕ) (w : ℝ) : ℝ :=
  ∫ t in u..u+w, modeVelocity m β d N t u

/-- At fixed cutoff the window integral is continuous at zero width. -/
theorem shrink_at_fixed_cutoff (m β d u : ℝ) (N : ℕ) :
    Tendsto (rightWindow m β d u N) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t => modeVelocity m β d N t u) := by
    unfold modeVelocity
    fun_prop
  have hp := intervalIntegral.continuous_primitive
    (μ := volume) (fun a b => hc.intervalIntegrable a b) u
  have h : Continuous (rightWindow m β d u N) := hp.comp (continuous_const.add continuous_id)
  simpa [rightWindow] using
    (h.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Set.Ioi 0) |>.tendsto

/-- Removing the cutoff first retains half the contact coefficient. Shrinking
the window first gives zero at every cutoff. -/
theorem iterated_window_limits {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (d u : ℝ) :
    Tendsto (fun w => limUnder atTop (fun N => rightWindow m β d u N w))
      (𝓝[>] 0) (𝓝 (rotorContactSusceptibility m / 2)) ∧
    Tendsto (fun N => limUnder (𝓝[>] 0) (rightWindow m β d u N)) atTop (𝓝 0) ∧
    0 < rotorContactSusceptibility m / 2 := by
  have he : (fun w => limUnder atTop (fun N => rightWindow m β d u N w)) =ᶠ[𝓝[>] 0]
      (fun w => rotorContactSusceptibility m / 2 + w * rotorSmoothTerm m β d) := by
    filter_upwards [Ioo_mem_nhdsGT hβ] with w hw
    exact (endpoint_windows hm hβ d u hw.1 hw.2).1.limUnder_eq
  refine ⟨?_, ?_, ?_⟩
  · have hc : Continuous (fun w : ℝ => rotorContactSusceptibility m / 2 + w * rotorSmoothTerm m β d) :=
      continuous_const.add (continuous_id.mul continuous_const)
    apply Tendsto.congr' he.symm
    simpa using hc.continuousAt.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  · simpa only [(shrink_at_fixed_cutoff m β d u _).limUnder_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · unfold rotorContactSusceptibility
    positivity

/-- Midpoint values for unit mass and period. -/
theorem midpoint_covariances :
    bridgeCov 1 1 (1/2) (1/2) = 1 / (16 * Real.pi ^ 2) ∧
    periodicCov 1 1 (1/2) (1/2) = 1 / (48 * Real.pi ^ 2) := by
  constructor <;> norm_num [bridgeCov, periodicCov, rotorContactSusceptibility, positionLimit] <;> ring

end
end LeanHEP.Topics.StrongCP.Audits.R001_122
