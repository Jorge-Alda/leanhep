/-
Copyright (c) 2027 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_227
import Mathlib.Analysis.PSeries

/-!
# Adversarial Audit Witness for `T001-227` (`R001-227`)

Concrete non-vacuity, non-degeneracy and hypothesis-necessity checks for
`LeanHEP.Topics.StrongCP.Extensions.T001_227`:

- `bilinear_nonvanishing_endpoint_witness`: `dirichletGreen_bilinear_deriv` at `I = 2`, `β = 3`,
  `f t = g t = t`, where `f 3 = g 3 = 3 ≠ 0`; the contact and constant parts do not cancel and the
  double integral equals `9 / 8`.
- `infinite_family_witness`: the spectral hypotheses hold for the infinite family `w k = 1`,
  `Δ k = (k + 1) ^ 2`. There `w` is not summable, so `spectralCorr w Δ 0 = 0` is a non-summable
  `tsum` value, while the integral over `ℝ` is `2 * spectralMomentSum w Δ > 0`.
- `perturbative_eq_spectral_subtraction`: taking the free number `M` of
  `perturbativeGroundEnergy_secondDeriv` to be `spectralMomentSum w Δ`, with remainder `0`, gives
  `susceptibilitySpectral I w Δ`.
- `cutoff_moment_pos`: for `1 ≤ Δ` and `0 < β` the cutoff second moment is strictly positive, so its
  time-first limit `0` is not the limit of an identically zero function.
- `negative_inertia_boundary`: for `I < 0` the unrestricted moment is `0` at every `β > 0` by the
  non-summable `tsum` convention, so `0 < I` cannot be weakened to `I ≠ 0` in
  `tendsto_rotorFullSecondMoment_atTop_beta`.
- `window_missing_contact`: on a window `[a, b]` with `0 < a ≤ b` the point-mass term contributes `0`,
  so `a ≤ 0` cannot be dropped in `fluctuation_order_noncommute`.
- `ground_slope_eq` and `twisted_momentum_eq_slope_iff`: for the free branch with `I ≠ 0`,
  `deriv (rotorGroundEnergy I) θ = θ * rotorContactSusceptibility I`, whereas the twisted-picture
  momentum `θ / (2 π)` equals that slope, for `θ ≠ 0`, only if `2 π I = 1`.

Signed-By: @arossia94 | model: claude-opus-5-6 | effort: unknown
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace LeanHEP.Topics.StrongCP.Audits.R001_227

open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.LocalGlobal
open LeanHEP.Topics.StrongCP.Extensions.T001_227

/-- `dirichletGreen_bilinear_deriv` at `I = 2`, `β = 3`, `f t = g t = t`: the endpoint values at
`β` do not vanish and the double integral is `9 / 2 - 27 / 8 = 9 / 8`. -/
theorem bilinear_nonvanishing_endpoint_witness :
    (∫ s in (0 : ℝ)..3, ∫ t in (0 : ℝ)..3, dirichletGreen 2 3 s t * 1 * 1) = 9 / 8 := by
  have h := dirichletGreen_bilinear_deriv (I := 2) (β := 3) two_ne_zero (by norm_num)
    (f := fun t => t) (f' := fun _ => 1) (g := fun t => t) (g' := fun _ => 1)
    (fun s _ => hasDerivAt_id s) (fun t _ => hasDerivAt_id t)
    continuousOn_const continuousOn_const
  rw [h]
  have h2 : (∫ s in (0 : ℝ)..3, s * s) = 9 := by
    simp_rw [← pow_two]
    rw [integral_pow]; norm_num
  rw [h2, integral_id]
  norm_num

/-- The spectral hypotheses hold for an infinite family with non-summable weights. -/
theorem infinite_family_witness :
    Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ∧
    ¬ Summable (fun _ : ℕ => (1 : ℝ)) ∧
    spectralCorr (fun _ : ℕ => (1 : ℝ)) (fun k => ((k : ℝ) + 1) ^ 2) 0 = 0 ∧
    (∫ τ : ℝ, spectralCorr (fun _ : ℕ => (1 : ℝ)) (fun k => ((k : ℝ) + 1) ^ 2) τ) =
      2 * spectralMomentSum (fun _ : ℕ => (1 : ℝ)) (fun k => ((k : ℝ) + 1) ^ 2) ∧
    0 < spectralMomentSum (fun _ : ℕ => (1 : ℝ)) (fun k => ((k : ℝ) + 1) ^ 2) := by
  have hs : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using h
  have hns : ¬ Summable (fun _ : ℕ => (1 : ℝ)) := fun h =>
    one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_cofinite_zero)
  refine ⟨hs, hns, ?_, ?_, ?_⟩
  · unfold spectralCorr
    exact tsum_eq_zero_of_not_summable fun h => hns (by simpa using h)
  · exact (integral_spectralCorr_eq_two_mul_tsum (fun _ => zero_le_one)
      (fun k => by positivity) hs).2
  · unfold spectralMomentSum
    exact hs.tsum_pos (fun k => by positivity) 0 (by norm_num)

/-- With `M = spectralMomentSum w Δ`, the assumed quadratic expansion (remainder `0`) has second derivative
`susceptibilitySpectral I w Δ` at `θ = 0`. -/
theorem perturbative_eq_spectral_subtraction {ι : Type*} (I E0 c1 : ℝ) (w Δ : ι → ℝ) :
    deriv (deriv fun θ : ℝ => E0 + (c1 / (2 * Real.pi * I)) * θ +
      (1 / (8 * Real.pi ^ 2 * I) - spectralMomentSum w Δ / (4 * Real.pi ^ 2 * I ^ 2)) * θ ^ 2 + 0) 0 =
      susceptibilitySpectral I w Δ := by
  have h := (perturbativeGroundEnergy_secondDeriv I E0 c1 (spectralMomentSum w Δ)
    (R := fun _ => (0 : ℝ)) (R' := fun _ => (0 : ℝ))
    (Eventually.of_forall fun θ => hasDerivAt_const θ (0 : ℝ)) rfl
    (hasDerivAt_const (0 : ℝ) (0 : ℝ))).2
  rw [h]
  unfold susceptibilitySpectral
  ring

/-- The cutoff second moment is strictly positive for `1 ≤ Δ` and `0 < β` (any real `I`). -/
theorem cutoff_moment_pos (I : ℝ) {β : ℝ} (hβ : 0 < β) {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    0 < rotorCutoffSecondMoment I β Δ := by
  have hden : 0 < rotorCutoffDenom I β Δ :=
    lt_of_lt_of_le one_pos (rotorCutoffDenom_ge_one I β Δ)
  have hnum : 0 < rotorCutoffNum I β Δ := by
    unfold rotorCutoffNum
    refine Finset.sum_pos' (fun n _ => by positivity) ⟨1, ?_, by positivity⟩
    simp only [Finset.mem_Icc]
    omega
  unfold rotorCutoffSecondMoment
  positivity

/-- For `I < 0` the unrestricted moment is the junk value `0` at every `β > 0`, hence it does not
tend to `rotorContactSusceptibility I`, which is nonzero. -/
theorem negative_inertia_boundary {I : ℝ} (hI : I < 0) :
    (∀ β : ℝ, 0 < β → rotorFullSecondMoment I β = 0) ∧
    rotorContactSusceptibility I ≠ 0 ∧
    ¬ Tendsto (fun β : ℝ => rotorFullSecondMoment I β) atTop
      (𝓝 (rotorContactSusceptibility I)) := by
  have hzero : ∀ β : ℝ, 0 < β → rotorFullSecondMoment I β = 0 := by
    intro β hβ
    have hden : rotorFullDenom I β = 0 := by
      unfold rotorFullDenom
      refine tsum_eq_zero_of_not_summable fun h => ?_
      have hc : 0 ≤ -(2 * Real.pi ^ 2 * I / β) := by
        rw [← neg_div]
        have : 0 ≤ Real.pi ^ 2 * (-I) := mul_nonneg (by positivity) (by linarith)
        exact div_nonneg (by linarith) hβ.le
      have h1 : Summable (fun _ : ℤ => (1 : ℝ)) :=
        Summable.of_nonneg_of_le (fun _ => zero_le_one)
          (fun n => Real.one_le_exp (mul_nonneg hc (sq_nonneg _))) h
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1.tendsto_cofinite_zero)
    unfold rotorFullSecondMoment
    rw [hden, div_zero, mul_zero]
  have hne : rotorContactSusceptibility I ≠ 0 := by
    unfold rotorContactSusceptibility
    have : 4 * Real.pi ^ 2 * I ≠ 0 := mul_ne_zero (by positivity) hI.ne
    exact one_div_ne_zero this
  refine ⟨hzero, hne, fun h => hne ?_⟩
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  exact (hzero β hβ).symm

/-- A window `[a, b]` with `0 < a ≤ b` misses the contact term at `0`, so the limit-first value is
`0` instead of `rotorContactSusceptibility I`. -/
theorem window_missing_contact (I : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ * windowIntegral ((1 / I : ℝ) : ℂ) 0 a b 0 = 0 := by
  rw [windowIntegral_eq _ _ 0 hab]
  have hmem : (0 : ℝ) ∉ Icc a b := fun h => absurd h.1 (not_le.mpr ha)
  simp [hmem]

/-- Slope of the free branch `(θ / (2 π))² / (2 I)` at every `θ`, for `I ≠ 0`. -/
theorem ground_slope_eq {I : ℝ} (hI : I ≠ 0) (θ : ℝ) :
    deriv (rotorGroundEnergy I) θ = θ * rotorContactSusceptibility I := by
  have hE : rotorGroundEnergy I = fun x => (1 / (8 * Real.pi ^ 2 * I)) * x ^ 2 := by
    funext x
    unfold rotorGroundEnergy
    field_simp
    ring
  have hd : HasDerivAt (fun x : ℝ => (1 / (8 * Real.pi ^ 2 * I)) * x ^ 2)
      ((1 / (8 * Real.pi ^ 2 * I)) * (2 * θ)) θ :=
    ((hasDerivAt_pow 2 θ).const_mul (1 / (8 * Real.pi ^ 2 * I))).congr_deriv (by norm_num)
  rw [hE, hd.deriv]
  unfold rotorContactSusceptibility
  field_simp
  ring

/-- The twisted-picture momentum `θ / (2 π)` is `2 π I` times the slope `θ χ`; for `θ ≠ 0` the two
agree exactly when `2 π I = 1`. -/
theorem twisted_momentum_eq_slope_iff {I θ : ℝ} (hI : I ≠ 0) (hθ : θ ≠ 0) :
    θ / (2 * Real.pi) = 2 * Real.pi * I * (θ * rotorContactSusceptibility I) ∧
    (θ / (2 * Real.pi) = θ * rotorContactSusceptibility I ↔ 2 * Real.pi * I = 1) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : θ / (2 * Real.pi) = 2 * Real.pi * I * (θ * rotorContactSusceptibility I) := by
    unfold rotorContactSusceptibility
    field_simp
    ring
  have hx : θ * rotorContactSusceptibility I ≠ 0 := by
    unfold rotorContactSusceptibility
    exact mul_ne_zero hθ (one_div_ne_zero (mul_ne_zero (by positivity) hI))
  refine ⟨h1, ?_⟩
  rw [h1]
  exact mul_eq_right₀ hx

end LeanHEP.Topics.StrongCP.Audits.R001_227
