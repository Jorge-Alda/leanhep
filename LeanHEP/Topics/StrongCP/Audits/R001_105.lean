/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_61
import LeanHEP.Topics.StrongCP.Extensions.T001_92
import LeanHEP.Topics.StrongCP.Extensions.T001_105

/-!
# Boundary checks for the finite-sector comparison

R001-105, Ai:2020ptm, CPlimits.tex L2082–2116 (EQ-32 and CLAIM-06).
The two-state tests use nonzero hopping. On the three-site ring, keeping
the displacement at one tests the sign and multiplicity of the ground modes.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_105

open LeanHEP.Topics.StrongCP.Extensions.T001_105 Filter
open scoped Topology

/-- At k = 1, diagonal energy two and hopping one, the odd denominator is positive
at every finite time although it decays to zero. The quotient stays at −1. -/
theorem odd_cancellation :
    (∀ T : ℝ, 0 < parityDen (-1) 1 2 1 T ∧
      parityNum (-1) 1 2 1 T / parityDen (-1) 1 2 1 T = -1) ∧
    Tendsto (fun T => parityDen (-1) 1 2 1 T) atTop (𝓝 0) := by
  have he (T : ℝ) : parityDen (-1) 1 2 1 T = Real.exp (-(3*T)) := by
    rw [parityDen_eq _ _ _ _ _ (.inr rfl), one_mul]
    congr 1
    ring
  refine ⟨fun T => ⟨by rw [he]; exact Real.exp_pos _, ?_⟩, ?_⟩
  · exact parity_ratio _ _ _ _ _ (.inr rfl) one_ne_zero
  · simp_rw [he]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3))

/-- Lean's total quotient at zero normalization gives zero for odd parity at b = 2 and c = 1. -/
theorem zero_normalization (T : ℝ) :
    parityNum (-1) 0 2 1 T / parityDen (-1) 0 2 1 T = 0 := by
  rw [(parity_zero_normalization _ _ _ _).2, div_zero]

/-- At b = 2, c = 1 and r = 1 the unshifted three-site ring retains its constant mode,
whereas taking the size limit first gives a kernel decaying to zero. -/
theorem threshold :
    Tendsto (fun T => rawRingKernel 3 2 1 T 1) atTop (𝓝 (1 / 3)) ∧
    Tendsto (fun T => rawRingContinuum 2 1 T 1) atTop (𝓝 0) := by
  constructor
  · simpa using rawRing_time_threshold (c := 1) (by norm_num) (M := 3) (by decide) 1
  · simpa using rawRing_continuum_threshold (c := 1) (by norm_num) 1

/-- On three sites with b = 2, c = −1 and r = 1, shifting by the ground energy
gives a limiting contribution of −1/3 from the two lowest modes together. -/
theorem three_site_projector :
    Tendsto (fun T => ringShiftedKernel 3 2 (-1) (ringModeEnergy 3 1 2 (-1)) T 1)
      atTop (𝓝 (-1 / 3)) := by
  have h := ring_negative_odd_limit (n := 1) (by decide) 2 (c := -1) (by norm_num) 1
  norm_num [Real.cos_pi_div_three] at h
  simpa only [neg_div] using h

open LeanHEP.Topics.StrongCP.ChargeCutoff LeanHEP.Topics.StrongCP.BesselKernel

/-- At a = b = 1 the Bessel kernel meets the charge-one hypothesis
for a total-charge cutoff at angle 2π/3.
Sending the exterior argument to infinity first yields no iterated limit. -/
theorem concrete_twist :
    ¬ ∃ L, IteratedLimit (fun N x =>
      total (2 * Real.pi / 3) N (inserted besselKernel 1 1 1) (besselKernel.w x) /
        total (2 * Real.pi / 3) N (besselKernel.w (1+1)) (besselKernel.w x))
      atTop atTop L := by
  apply integer_odd_twist besselKernel (a := 1) (b := 1) one_pos one_pos
  exact Complex.ofReal_ne_zero.mpr
    (LeanHEP.Topics.StrongCP.Extensions.T001_92.besselI_pos 1 one_pos).ne'

end LeanHEP.Topics.StrongCP.Audits.R001_105
