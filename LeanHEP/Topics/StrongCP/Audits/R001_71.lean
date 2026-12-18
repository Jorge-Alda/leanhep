/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_71

/-!
# Rates of growth in the second-order expansion (R001-71)

We keep the two cutoffs fixed while taking the large-volume limit in
Ai:2024cnp, EQ-12. For a denominator whose first nonvanishing coefficient
is of order two, the rate of growth still depends on the numerator.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_71

open Filter Topology
open LeanHEP.Topics.StrongCP.BesselHigherOrder
open LeanHEP.Topics.StrongCP.BesselKernel
open LeanHEP.Topics.StrongCP.ExteriorRemoval
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel

noncomputable section

/-- A scaled limit only yields a nonzero leading term if its coefficient is nonzero. -/
lemma nonzero_limit_iff {f : ℝ → ℂ} {a b : ℂ} (hb : b ≠ 0)
    (hf : Tendsto f atTop (𝓝 (a / b))) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto f atTop (𝓝 L)) ↔ a ≠ 0 := by
  constructor
  · rintro ⟨L, hL, h⟩ ha
    apply hL
    rw [tendsto_nhds_unique h hf, ha, zero_div]
  · exact fun ha => ⟨_, div_ne_zero ha hb, hf⟩

/-- On either kind of window, once the leading numerator coefficient
vanishes, linear growth requires a nonzero first-order coefficient. -/
theorem linear_rate_iff {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (ho : coeff0 m θ α M N O = 0) (hz : coeff0 m θ α M N Z = 0)
    (hz' : coeff1 m θ α M N Z = 0) (hz'' : coeff2 m θ α M N Z ≠ 0) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun x =>
      (eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z) /
        (x : ℂ)) atTop (𝓝 L)) ↔ coeff1 m θ α M N O ≠ 0 :=
  nonzero_limit_iff hz'' (second_order_linear_blowup ho hz hz' hz'')

/-- Regularity of the phase sum by itself does not imply quadratic growth. -/
theorem quadratic_rate_iff {m M N : ℕ} {θ α : ℝ} {O Z : ℤ → ℂ}
    (hz : coeff0 m θ α M N Z = 0) (hz' : coeff1 m θ α M N Z = 0)
    (hz'' : coeff2 m θ α M N Z ≠ 0) :
    (∃ L : ℂ, L ≠ 0 ∧ Tendsto (fun x =>
      (eq12Sum besselKernel m θ α M N x O / eq12Sum besselKernel m θ α M N x Z) /
        (x : ℂ) ^ 2) atTop (𝓝 L)) ↔ coeff0 m θ α M N O ≠ 0 :=
  nonzero_limit_iff hz'' (second_order_quadratic_blowup (O := O) hz hz' hz'')

/-- At every regular window with zero phases, the fourth difference as
both numerator and denominator gives an ordinary quotient equal to one
on a tail. Both scaled limits vanish for the very same data. -/
theorem regular_finite_contrast (N : ℕ) :
    let F := fun x => eq12Sum besselKernel 0 0 0 2 N x Z_diff4
    phaseWindowSum (effAngle 0 0 0) N ≠ 0 ∧
    coeff0 0 0 0 2 N Z_diff4 = 0 ∧ coeff1 0 0 0 2 N Z_diff4 = 0 ∧
    coeff2 0 0 0 2 N Z_diff4 ≠ 0 ∧
    (∀ᶠ x in atTop, F x ≠ 0 ∧ F x / F x = 1) ∧
    Tendsto (fun x => (F x / F x) / (x : ℂ)) atTop (𝓝 0) ∧
    Tendsto (fun x => (F x / F x) / (x : ℂ) ^ 2) atTop (𝓝 0) := by
  obtain ⟨hs, h0, h1, h2, hden, _⟩ := regular_double_zero_witness N
  have hn : coeff2 0 0 0 2 N Z_diff4 ≠ 0 := by
    rw [h2]
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  refine ⟨hs, h0, h1, hn, hden.mono fun _ hx => ⟨hx, div_self hx⟩, ?_, ?_⟩
  · simpa only [h1, zero_div] using second_order_linear_blowup h0 h0 h1 hn
  · simpa only [h0, zero_div] using second_order_quadratic_blowup (O := Z_diff4) h0 h1 hn

/-- A nonzero linear rate rules out every finite limit of the original quotient. -/
lemma no_finite_limit {f : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : Tendsto (fun x => f x / (x : ℂ)) atTop (𝓝 c)) :
    ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hzero := hL.mul ((Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero)
  rw [Complex.ofReal_zero, mul_zero] at hzero
  apply hc
  apply tendsto_nhds_unique h
  simpa only [Function.comp_def, Complex.ofReal_inv, div_eq_mul_inv] using hzero

/-- In contrast, the cube-root example with a point insertion has an
eventually nonzero denominator and no finite unscaled limit. -/
theorem cancelling_divergence :
    let F := fun x => eq12Sum besselKernel 0 (2 * Real.pi / 3) 0 1 1 x
    (∀ᶠ x in atTop, F x Z_cancel ≠ 0) ∧
    ¬ ∃ L, Tendsto (fun x => F x delta0 / F x Z_cancel) atTop (𝓝 L) := by
  obtain ⟨_, _, _, _, hden, _, hlin⟩ := cancelling_double_zero_witness
  exact ⟨hden, no_finite_limit (c := 4 / 3) (by norm_num) hlin⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_71
