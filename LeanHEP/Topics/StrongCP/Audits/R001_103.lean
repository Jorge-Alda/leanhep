import LeanHEP.Topics.StrongCP.Extensions.T001_103

/-!
# Charge fluctuations at fixed phase and fixed charge

R001-103, Ai:2020ptm, CPlimits.tex L2123–2140 and L2213–2222
(DEF-03, LIMIT-05 and EQ-18).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_103

open Filter Topology
open Extensions.T001_103 Extensions.T001_92
open PhaseFactorizedSectorModel OddRootOfUnityClassification AnalyticInsertion

/-- At unit coupling, volume two and phase π/2 the raw second moment per volume
is −8. The connected moment per volume is zero. -/
theorem moments_at_half_pi :
    susceptibility 1 2 (Real.pi / 2) = -8 ∧
    susceptibility 1 2 (Real.pi / 2) - (mean 2 (Real.pi / 2))^2 / 2 = 0 := by
  constructor
  · have h := phased_moment 1 (Real.pi / 2) (Ω := 2) (by norm_num)
    norm_num at h ⊢
    exact h
  · obtain ⟨hraw, hlog⟩ := connected_moment 1 (Real.pi / 2) (Ω := 2) (by norm_num)
    rw [hlog] at hraw
    simpa using hraw

/-- At phase 2π/3 and unit coupling the exact denominator is eventually nonzero
for each cutoff. The residue of the cutoff modulo three determines the inner limit. -/
theorem cubic_phase_by_cutoff (N : ℕ) :
    (∀ᶠ Ω : ℝ in atTop,
      (Ω : ℂ) * phaseWeightedDen normalized (2 * Real.pi / 3) N (2 * Ω) ≠ 0) ∧
    Tendsto (raw 1 (2 * Real.pi / 3) N) atTop
      (𝓝 (if N % 3 = 1 then (-4 : ℂ) else 0)) := by
  have hphase : phaseWindowSum (2 * Real.pi / 3) N = 0 ↔ N % 3 = 1 := by
    have h := phaseWindowSum_rat_eq_zero_iff (1 : ℤ) (by decide : 0 < (3 : ℕ))
      (by decide) N
    simpa using h.trans (show (1 < 3 ∧ 3 ∣ 2 * N + 1) ↔ N % 3 = 1 by omega)
  refine ⟨by simpa using defined_on_tail (κ := 1) one_pos (2 * Real.pi / 3) N, ?_⟩
  split_ifs with h
  · simpa using cancelling_window (κ := 1) one_pos (hphase.mpr h)
  · exact regular_window one_pos (mt hphase.mp h)

/-- For total charge −2 and unit coupling, the global fixed-charge expression tends
to zero. In a fixed subvolume of size three the moment per unit subvolume tends to
two as the complement grows. -/
theorem fixed_charge_and_subvolume :
    Tendsto (fun Ω : ℝ => 4 * Extensions.T001_92.sectorZ (-2) Ω / (Ω * Extensions.T001_92.sectorZ (-2) Ω)) atTop (𝓝 0) ∧
    Tendsto (fun Ω₂ : ℝ => splitMoment (-2) 3 Ω₂ / 3) atTop (𝓝 2) := by
  constructor
  · apply (fixed_limit (-2)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω hΩ
    have h := (fixed_sector (-2) (κ := 1) one_pos hΩ).2
    norm_num at h ⊢
    exact h.symm
  · simpa using split_susceptibility (-2) (κ := 1) (Ω₁ := 3) one_pos (by norm_num)

end LeanHEP.Topics.StrongCP.Audits.R001_103
