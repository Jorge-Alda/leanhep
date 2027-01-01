/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_27

/-!
# Testing the amplitude hypothesis in the radial comparison

We test the amplitude condition for the two-dimensional integral at γ = 1
and check the logarithmic zero separately at γ = 0.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R_F002_27

open Filter Topology
open scoped Real
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_27

/-- Fix K, μ, Λ > 0 with μΛ < 1 and c₀ ≥ 0. At γ = 1, the strict bound holds
eventually as ε tends to zero from above exactly when the amplitude is positive. -/
theorem comparison_iff_positive_amplitude {c c₀ K μ Λ : ℝ}
    (hc₀ : 0 ≤ c₀) (hK : 0 < K) (hμ : 0 < μ) (hΛ : 0 < Λ) (hμΛ : μ * Λ < 1) :
    (∀ᶠ ε in 𝓝[>] 0,
      c₀ / (K ^ 2 * (Real.log (1 / (μ * ε))) ^ 2 * ε ^ 2) <
        radialAnnulusIntegral 2 c μ 1 ε Λ) ↔ 0 < c := by
  refine ⟨?_, fun hc => log1_violates_beta2_bound hc hK hμ hΛ hμΛ⟩
  intro h
  obtain ⟨ε, hlt, hε, hεΛ⟩ := (h.and (Ioo_mem_nhdsGT hΛ :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Set.Ioo 0 Λ)).exists
  have hpos : 0 < radialAnnulusIntegral 2 c μ 1 ε Λ :=
    lt_of_le_of_lt (by positivity) hlt
  by_contra! hc
  apply hpos.not_ge
  unfold radialAnnulusIntegral
  refine mul_nonpos_of_nonneg_of_nonpos (by change 0 ≤ 2 * π; positivity) ?_
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg hεΛ.le ?_
  intro r hr
  have hrpos := hε.trans_le hr.1
  have hlog := log_inv_pos_on_Icc hμ hε hμΛ hr
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hc (Real.rpow_nonneg hrpos.le _))
    (Real.rpow_nonneg hlog.le _))

/-- At μ = 2, Λ = 1/4 and γ = 1, the benchmark with K = 3 and c₀ = 5
lies strictly between the c = 0 and c = 2 integrals for sufficiently small ε > 0. -/
theorem benchmark_between_amplitudes :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      radialAnnulusIntegral 2 0 2 1 ε (1 / 4) <
        5 / (3 ^ 2 * (Real.log (1 / (2 * ε))) ^ 2 * ε ^ 2) ∧
      5 / (3 ^ 2 * (Real.log (1 / (2 * ε))) ^ 2 * ε ^ 2) <
        radialAnnulusIntegral 2 2 2 1 ε (1 / 4) := by
  have h := log1_violates_beta2_bound (c := 2) (c₀ := 5) (K := 3) (μ := 2) (Λ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [h, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with ε hlt hε
  refine ⟨?_, hlt⟩
  have he := hε.1
  have hlog : 0 < Real.log (1 / (2 * ε)) :=
    log_inv_pos_on_Icc (Λ := 1 / 4) (by norm_num) he (by norm_num) ⟨le_rfl, hε.2.le⟩
  have hz : radialAnnulusIntegral 2 0 2 1 ε (1 / 4) = 0 := by
    simp [radialAnnulusIntegral]
  rw [hz]
  positivity

/-- For μ = c = 2 on [1/4, 1/2] the logarithm vanishes at the upper endpoint.
Its zeroth power is one and the two-dimensional integral at γ = 0 equals 24π. -/
theorem zero_at_upper_endpoint :
    Real.log (1 / ((2 : ℝ) * (1 / 2))) = 0 ∧
    Real.log (1 / ((2 : ℝ) * (1 / 2))) ^ (-(0 : ℝ)) = 1 ∧
    radialAnnulusIntegral 2 2 2 0 (1 / 4) (1 / 2) = 24 * π := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [exact_powerlaw_2d (by norm_num) (by norm_num)]
  norm_num [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 4),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_two]
  ring

end LeanHEP.Topics.ContinuumQCD.Audits.R_F002_27
