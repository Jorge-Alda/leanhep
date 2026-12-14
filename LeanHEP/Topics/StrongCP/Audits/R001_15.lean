/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_15

/-!
# R001-15 — Test the two ratios on the same fifth-root window

Use θ = 6π/5 so that tan(θ/2) is negative. At N = 5k+2 the forward-shift
limit must have positive imaginary part. The strict window in Ai:2022htq, lines 151–159,
has cutoff one larger than the inclusive window used in the extension.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_15

open Filter Topology
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity

noncomputable section

def angle : ℝ := 6 * Real.pi / 5

/-- A positive strict cutoff C represents exactly the inclusive window C−1. -/
lemma strict_window (C : ℕ) (hC : 0 < C) :
    Finset.Ioo (-(C : ℤ)) (C : ℤ) = sectorWindow (C - 1) := by
  ext n
  simp only [Finset.mem_Ioo, sectorWindow, Finset.mem_Icc]
  omega

lemma fifth_root_zeros (N : ℕ) :
    phaseWindowSum angle N = 0 ↔ ∃ k : ℕ, N = 5 * k + 2 := by
  have h := phaseWindowSum_odd_rat_eq_zero_iff 3 (q := 5) ⟨2, rfl⟩
    (by decide) (by decide) N
  rw [show 2 * Real.pi * ((3 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = angle by
    unfold angle
    push_cast
    ring] at h
  exact h

/-- The strict cutoff starts cancelling at 3 and repeats every five. -/
theorem strict_cutoff_zeros (C : ℕ) (hC : 0 < C) :
    (∑ n ∈ Finset.Ioo (-(C : ℤ)) (C : ℤ), phaseExp angle ^ n) = 0 ↔
      ∃ k : ℕ, C = 5 * k + 3 := by
  rw [strict_window C hC, ← phaseWindowSum_eq_zpow, fifth_root_zeros]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by omega⟩

/-- At the even denominator 10 the unmodified sum never vanishes.
The alternating sign moves the same angle onto the fifth-root locus. -/
theorem alternating_control (N : ℕ) :
    phaseWindowSum (Real.pi / 5) N ≠ 0 ∧
    (signFlippedPhaseWindowSum (Real.pi / 5) N = 0 ↔ ∃ k : ℕ, N = 5 * k + 2) := by
  constructor
  · have h := phaseWindowSum_ne_zero_of_even_denom 1 (q := 10)
      (by decide) (by decide) ⟨5, rfl⟩ N
    rw [show 2 * Real.pi * ((1 : ℤ) : ℝ) / ((10 : ℕ) : ℝ) = Real.pi / 5 by
      push_cast
      ring] at h
    exact h
  · rw [signFlippedPhaseWindowSum_eq_shift,
      show Real.pi / 5 + Real.pi = angle by unfold angle; ring, fifth_root_zeros]

/-- Independently check the orientation of the shift by the quadrant. -/
theorem positive_imaginary_part :
    0 < ((1 : ℂ) - 2 * Complex.I * (Real.tan (angle / 2) : ℂ)).im := by
  have hsin : 0 < Real.sin (angle / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by unfold angle; linarith [Real.pi_pos])
      (by unfold angle; linarith [Real.pi_pos])
  have hcos : Real.cos (angle / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by unfold angle; linarith [Real.pi_pos])
      (by unfold angle; linarith [Real.pi_pos])
  have ht : Real.tan (angle / 2) < 0 := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_neg_of_pos_of_neg hsin hcos
  simp [-Complex.ofReal_tan]
  linarith

/-- Check the average directly at finite x. Its correction to the denominator
is a multiple of the unweighted phase sum, so it cancels on the zero locus. -/
lemma average_correction (θ : ℝ) (N : ℕ) (x : ℝ) :
    derivativeNum (besselDerivWeight toyBesselModel) θ N x =
      phaseWeightedDen toyBesselModel θ N x - phaseWindowSum θ N / (2 * (x : ℂ)) := by
  rw [phaseWindowSum_eq_zpow, div_eq_mul_inv _ (2 * (x : ℂ)), Finset.sum_mul]
  unfold derivativeNum phaseWeightedDen
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold besselDerivWeight toyBesselModel
  push_cast
  ring

/-- This exact identity for toy weights needs a nonzero denominator.
For example x = 0 would otherwise give a totalized quotient of zero. -/
theorem average_on_fifth_root (k : ℕ) (x : ℝ)
    (hD : phaseWeightedDen toyBesselModel angle (5 * k + 2) x ≠ 0) :
    derivativeRatio (besselDerivWeight toyBesselModel) toyBesselModel angle (5 * k + 2) x = 1 := by
  have hzero := (fifth_root_zeros (5 * k + 2)).mpr ⟨k, rfl⟩
  rw [derivativeRatio, average_correction, hzero, zero_div, sub_zero, div_self hD]

/-- Both observables use the same nontrivial weights and the same cutoff.
Only the forward shift retains an imaginary part after the inner limit. -/
theorem paired_limits (k : ℕ) :
    let N := 5 * k + 2
    (∀ᶠ x in atTop, phaseWeightedDen toyBesselModel angle N x ≠ 0) ∧
    Tendsto (derivativeRatio (besselDerivWeight toyBesselModel) toyBesselModel angle N)
      atTop (𝓝 (1 : ℂ)) ∧
    Tendsto (shiftedPhaseRatio toyBesselModel angle N) atTop
      (𝓝 ((1 : ℂ) - 2 * Complex.I * (Real.tan (angle / 2) : ℂ))) ∧
    Tendsto (shiftedPhaseRatio toyBesselModel angle (5 * k)) atTop (𝓝 (1 : ℂ)) := by
  have hzero := (fifth_root_zeros (5 * k + 2)).mpr ⟨k, rfl⟩
  have hne : phaseWindowSum angle (5 * k) ≠ 0 := by
    rw [ne_eq, fifth_root_zeros]
    rintro ⟨j, hj⟩
    omega
  have hb := toyBesselModel_asymptotic
  exact ⟨phaseWeightedDen_eventually_ne_zero hb angle _,
    derivativeRatio_tendsto_one (besselDerivWeight_asymptotic hb) hb angle _,
    shiftedPhaseRatio_tendsto_of_eq_zero hb hzero,
    shiftedPhaseRatio_tendsto_one_of_ne_zero hb hne⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_15
