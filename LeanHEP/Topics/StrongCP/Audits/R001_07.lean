/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Claims.OrderOfLimits

/-! # Fixed-sector phase cancellation at nonzero and zero weight (R001-07) -/

namespace LeanHEP.Topics.StrongCP.Audits.R001_07

/-- An even weight that vanishes at volume one and is positive at volume two. -/
def model : PhaseFactorizedSectorModel where
  g n Ω := (1 + (n : ℝ) ^ 2) * (Ω - 1) ^ 2
  g_neg n Ω := by simp

/-- At angle π/2 and sector one, the partition weight is 2i. Normalizing the
observable with weight 1+i gives (1+i)/2. -/
theorem nonzero_weight_witness :
    model.sectorZ (Real.pi / 2) 1 2 = 2 * Complex.I ∧
      Complex.I * (1 + Complex.I) / model.sectorZ (Real.pi / 2) 1 2 =
        (1 + Complex.I) / 2 := by
  have hg : model.g 1 2 = 2 := by norm_num [model]
  have hphase : Complex.exp (Complex.I * (↑(1 : ℤ) : ℂ) * (↑(Real.pi / 2) : ℂ)) =
      Complex.I := by
    simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
  constructor
  · rw [PhaseFactorizedSectorModel.sectorZ, hphase, hg, Complex.ofReal_ofNat, mul_comm]
  · have h := single_sector_phase_cancels model (1 + Complex.I) (Real.pi / 2) 1 2
        (by rw [hg]; norm_num)
    simpa only [hphase, hg, Complex.ofReal_ofNat] using h

/-- At volume one the same sector has zero partition weight at every angle.
Lean's total division then returns zero even for the nonzero observable weight 1+i. -/
theorem zero_weight_boundary (θ : ℝ) :
    model.sectorZ θ 1 1 = 0 ∧
      Complex.exp (Complex.I * (θ : ℂ)) * (1 + Complex.I) / model.sectorZ θ 1 1 = 0 := by
  have hZ : model.sectorZ θ 1 1 = 0 := by simp [PhaseFactorizedSectorModel.sectorZ, model]
  exact ⟨hZ, by simp [hZ]⟩

end LeanHEP.Topics.StrongCP.Audits.R001_07
