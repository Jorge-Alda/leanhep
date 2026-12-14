/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_26

/-!
# Blind Adversarial Audit Witness for `R001-26` (Reviewing `T001-26`)

`T001-26` (`track: extension`) formalizes the zero-volume normalization dichotomy and the
half-circle `sinc` counterexample in `LeanHEP/Topics/StrongCP/Extensions/T001_26.lean`.
This file certifies `T001-26` by exercising `ZeroVolume` across three regimes:

1. **Non-vacuous positive-branch witness (`r001_26_delta_model_normalized`):**
   `expDelta n Ω = if n = 0 then Real.exp (-Ω) else 0` satisfies `SubvolumeConvolution`,
   absolute summability at `Ω = 0`, and non-vanishing on `Ω ≥ 0`; `normalization_iff` recovers
   `expDelta n 0 = if n = 0 then 1 else 0`.
2. **Concrete `sinc` values & counterexample (`r001_26_sinc_values_and_counterexample`):**
   Verifies `sincCoeff 0 = 1/2`, `sincCoeff 1 = 1/π`, `sincCoeff (-1) = 1/π`, `sincCoeff 2 = 0`
   alongside `sinc_counterexample`.
3. **Domain boundary `Ω < 0` (`r001_26_negative_omega_unconstrained`):**
   A model vanishing on `Ω ≥ 0` but equal to `1` at `(0, -1)` satisfies `SubvolumeConvolution`
   and `zero_slice`, yet fails the `0 ≤ Ω` non-vanishing hypothesis of `normalization_iff`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_26

open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.ZeroVolume

noncomputable section

/-- Nontrivial real convolution family `g n Ω = if n = 0 then exp (-Ω) else 0`. -/
def expDelta (n : ℤ) (Ω : ℝ) : ℝ :=
  if n = 0 then Real.exp (-Ω) else 0

/-- Non-vacuity witness for `normalization_iff`: `expDelta` satisfies `SubvolumeConvolution`,
is absolutely summable at `Ω = 0`, and is nonzero on `Ω ≥ 0`, yielding `g n 0 = δ_{n,0}`. -/
theorem r001_26_delta_model_normalized :
    SubvolumeConvolution expDelta ∧
      (∀ n : ℤ, expDelta n 0 = if n = 0 then 1 else 0) := by
  have hterm (n : ℤ) (Ω₁ Ω₂ : ℝ) :
      (fun k : ℤ => expDelta k Ω₁ * expDelta (n - k) Ω₂) =
        fun k : ℤ => if k = 0 then (if n = 0 then Real.exp (-(Ω₁ + Ω₂)) else 0) else 0 := by
    funext k
    by_cases hk : k = 0
    · subst hk
      by_cases hn : n = 0
      · simp [expDelta, hn, ← Real.exp_add, add_comm]
      · simp [expDelta, hn]
    · simp [expDelta, hk]
  have hconv : SubvolumeConvolution expDelta := by
    refine ⟨fun n Ω₁ Ω₂ _ _ => ?_, fun n Ω₁ Ω₂ _ _ => ?_⟩
    · rw [hterm]
      exact (hasSum_ite_eq (0 : ℤ) _).summable
    · rw [hterm, tsum_ite_eq]
      simp [expDelta]
  have hs : Summable (fun n : ℤ => ‖expDelta n 0‖) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp only [Finset.mem_singleton] at hn
    simp [expDelta, hn]
  have hne : ∃ n Ω, 0 ≤ Ω ∧ expDelta n Ω ≠ 0 := ⟨0, 0, le_rfl, by simp [expDelta]⟩
  exact ⟨hconv, (normalization_iff hconv).mpr ⟨hs, hne⟩⟩

/-- Concrete values of `sincCoeff` at `n = 0, 1, -1, 2` alongside `sinc_counterexample`. -/
theorem r001_26_sinc_values_and_counterexample :
    sincCoeff 0 = 1 / 2 ∧
      sincCoeff 1 = 1 / Real.pi ∧
      sincCoeff (-1) = 1 / Real.pi ∧
      sincCoeff 2 = 0 ∧
      SubvolumeConvolution sincModel.g ∧
      ¬ Summable (fun n : ℤ => ‖sincModel.g n 0‖) := by
  have h1 : sincCoeff 1 = 1 / Real.pi := by
    unfold sincCoeff
    simp [Real.sin_pi_div_two]
  have hm1 : sincCoeff (-1) = 1 / Real.pi := by
    rw [sincCoeff_neg, h1]
  have h2 : sincCoeff 2 = 0 := by
    unfold sincCoeff
    have harg : ((2 : ℤ) : ℝ) * Real.pi / 2 = Real.pi := by push_cast; ring
    simp [harg, Real.sin_pi]
  exact ⟨sincCoeff_zero, h1, hm1, h2, sinc_counterexample.1, sinc_counterexample.2.2.2.2.2.2⟩

/-- Model vanishing on `Ω ≥ 0` but equal to `1` at `Ω = -1`. -/
def negOnlyModel (n : ℤ) (Ω : ℝ) : ℝ :=
  if Ω < 0 ∧ n = 0 then 1 else 0

/-- Domain boundary check (`Ω < 0`): `negOnlyModel` is nonzero at `Ω = -1`, yet satisfies
`SubvolumeConvolution`, vanishes on all `Ω ≥ 0` (`zero_slice`), and fails `g n 0 = δ_{n,0}`. -/
theorem r001_26_negative_omega_unconstrained :
    SubvolumeConvolution negOnlyModel ∧
      negOnlyModel 0 (-1) = 1 ∧
      (∀ n Ω, 0 ≤ Ω → negOnlyModel n Ω = 0) ∧
      ¬ (∀ n : ℤ, negOnlyModel n 0 = if n = 0 then 1 else 0) := by
  have hzero : ∀ n Ω, 0 ≤ Ω → negOnlyModel n Ω = 0 := by
    intro n Ω hΩ
    unfold negOnlyModel
    have : ¬ Ω < 0 := not_lt.mpr hΩ
    simp [this]
  have hconv : SubvolumeConvolution negOnlyModel := by
    refine ⟨fun n Ω₁ Ω₂ h₁ h₂ => ?_, fun n Ω₁ Ω₂ h₁ h₂ => ?_⟩
    · simp [hzero _ _ h₁, hzero _ _ h₂]
    · simp [hzero _ _ (add_nonneg h₁ h₂), hzero _ _ h₁, hzero _ _ h₂]
  have hfail : ¬ (∀ n : ℤ, negOnlyModel n 0 = if n = 0 then 1 else 0) := by
    intro h
    have h0 := h 0
    simp [negOnlyModel] at h0
  exact ⟨hconv, by norm_num [negOnlyModel],
    fun n Ω hΩ => zero_slice hconv (fun k => hzero k 0 le_rfl) n hΩ, hfail⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_26
