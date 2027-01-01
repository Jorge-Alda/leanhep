/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_27

/-!
# Independent checks of the radial cutoff and logarithmic comparison

The witnesses test the orientation and normalization in two and four dimensions,
the role of a fixed outer radius, and the hypotheses of the logarithmic comparison.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_27

open Filter MeasureTheory Topology
open scoped Real
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_27

noncomputable section

/-- At inner radius one quarter and outer radius one half, the power-law
integrals with unit amplitude and scale have values `12π` and `120π²`. -/
theorem powerlaw_values :
    radialAnnulusIntegral 2 1 1 0 (1 / 4) (1 / 2) = 12 * π ∧
    radialAnnulusIntegral 4 1 1 0 (1 / 4) (1 / 2) = 120 * π ^ 2 := by
  constructor
  · rw [exact_powerlaw_2d (by norm_num) (by norm_num)]
    norm_num
    ring
  · rw [exact_powerlaw_4d (by norm_num) (by norm_num)]
    norm_num
    ring

/-- With the outer radius twice the positive inner radius, the scaled unit-amplitude
two-dimensional power-law integral is exactly three quarters of π. -/
theorem moving_outer_radius (e : ℝ) (he : 0 < e) :
    e ^ 2 * radialAnnulusIntegral 2 1 1 0 e (2 * e) = 3 * π / 4 := by
  rw [exact_powerlaw_2d he (by positivity)]
  norm_num [Real.rpow_neg he.le, Real.rpow_neg (by positivity : 0 ≤ 2 * e)]
  field_simp [he.ne']
  ring

/-- At zero amplitude the annulus integral vanishes, so it cannot strictly exceed
the nonnegative comparison function even arbitrarily close to the origin. -/
theorem zero_amplitude_fails_comparison :
    ¬ ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 / ((Real.log (1 / ε)) ^ 2 * ε ^ 2) < radialAnnulusIntegral 2 0 1 1 ε (1 / 2) := by
  intro h
  obtain ⟨ε, hε⟩ := h.exists
  have hnonneg : 0 ≤ 1 / ((Real.log (1 / ε)) ^ 2 * ε ^ 2) := by positivity
  have hzero : radialAnnulusIntegral 2 0 1 1 ε (1 / 2) = 0 := by
    simp [radialAnnulusIntegral]
  exact hnonneg.not_gt (hzero ▸ hε)

/-- Positive unit amplitude gives eventual strict comparison at the same parameters. -/
theorem unit_amplitude_satisfies_comparison :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      1 / ((Real.log (1 / ε)) ^ 2 * ε ^ 2) < radialAnnulusIntegral 2 1 1 1 ε (1 / 2) := by
  simpa only [one_pow, one_mul] using
    (log1_violates_beta2_bound (c := 1) (c₀ := 1) (K := 1) (μ := 1) (Λ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- The logarithm has an interior zero on this annulus. -/
theorem interior_log_zero :
    (1 : ℝ) ∈ Set.Ioo (1 / 2) 2 ∧
      (1 : ℝ) ∈ Set.Icc (1 / 2) 2 ∧ Real.log (1 / ((1 : ℝ) * 1)) = 0 := by
  norm_num [Set.mem_Icc, Set.mem_Ioo]

/-- With `γ = 0`, the full radial integrand is continuous at the logarithmic zero. -/
theorem zero_exponent_integrand_continuous :
    ContinuousAt (fun r : ℝ => 1 * r ^ (-(2 : ℝ) - 1) *
      (Real.log (1 / (1 * r))) ^ (-(0 : ℝ))) 1 := by
  simp only [neg_zero, Real.rpow_zero, one_mul, mul_one]
  exact continuousAt_id.rpow_const (Or.inl (by norm_num : (1 : ℝ) ≠ 0))

/-- The power-law integral has a finite positive value across the logarithmic zero. -/
theorem zero_exponent_crossing_integral :
    radialAnnulusIntegral 2 1 1 0 (1 / 2) 2 = 15 * Real.pi / 4 := by
  rw [exact_powerlaw_2d (by norm_num) (by norm_num)]
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  ring

/-- The upper endpoint can exceed `1 / μ` while the annulus excludes `1 / μ`. -/
theorem upper_condition_outside_annulus :
    1 ≤ (1 : ℝ) * 3 ∧ 1 / (1 : ℝ) ∉ Set.Icc 2 3 := by
  norm_num [Set.mem_Icc]

/-- For `γ = -1`, the logarithmic factor vanishes at the same point. -/
theorem negative_one_exponent_zero_factor :
    (Real.log (1 / ((1 : ℝ) * 1))) ^ (-(-1 : ℝ)) = 0 := by norm_num


end

end LeanHEP.Topics.ContinuumQCD.Audits.R002_27
