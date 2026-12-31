/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_199
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Prod

/-!
# T001-204: 1D sharp-window massive-correlator susceptibility vs 4D Gaussian window

Extends `T001-199` (which evaluated the smooth 4D Gaussian window `exp(-r² / R²)` for the
massive correlator `χ₀ * p² / (p² + m_K²)` in `Ai:2024cnp`, `arXiv:2404.16026v2`,
`cpconservation.tex` L1106–1135, `#EQ-98`, `#EQ-99`, `#CLAIM-132`..`#CLAIM-135`) by evaluating
the exact susceptibility on a sharp 1D spatial window `[-R, R]` and contrasting its exponential
large-radius decay against `T001-199`'s algebraic `2 / z = 8 / (R² m_K²)` Gaussian-window tail,
keeping continuum 4D QCD renormalization separate:

1. **Exact 1D sharp-window susceptibility in position space (Section 1):**
   Using (for `m_K > 0`) the algebraic decomposition `p² / (p² + m_K²) = 1 - m_K² / (p² + m_K²)`
   together with the 1D Yukawa/Lorentzian kernel `(m_K / 2) * exp(-m_K * |x|)`, defines
   `sharpSusceptibility χ₀ R mK := χ₀ * (1 - (mK / 2) * ∫ x in (-R)..R, exp(-mK * |x|))`
   (for all `χ₀, R, mK : ℝ`) and proves:
   - `sharpSusceptibility χ₀ R mK = χ₀ * exp(-mK * R)` for every `χ₀, mK : ℝ` and `R ≥ 0`
     (`sharpSusceptibility_eq_exp`), including boundary cases `mK = 0` (`= χ₀`) and `R = 0` (`= χ₀`);
   - for `R ≤ 0` under the oriented interval integral,
     `sharpSusceptibility χ₀ R mK = χ₀ * (2 - exp(mK * R))` (`sharpSusceptibility_neg_radius`);
   - for `u := mK * R > 0`, `sharpShape u := exp(-u)` lies in `(0, 1)` (`sharpShape_bounds`) and
     is strictly decreasing on `ℝ` (`sharpShape_strictAnti`), tending to `1` as `u → 0⁺` and to
     `0` as `u → +∞`;
   - for fixed `mK > 0`, `sharpSusceptibility χ₀ R mK → χ₀` as `R → 0⁺` and `→ 0` as `R → +∞`;
     for fixed `R > 0`, `sharpSusceptibility χ₀ R mK → χ₀` as `mK → 0⁺`, exhibiting the same
     non-commuting limit order for `χ₀ ≠ 0` (`lim_{R → ∞} lim_{mK → 0⁺} = χ₀ ≠ 0 = lim_{mK → 0⁺} lim_{R → ∞}`).

2. **Equivalent 1D Fourier / sinc-kernel representation and $L^1$ subtlety (Section 2):**
   Defines the continuous sinc kernel `sincKernel R p := (R / π) * Real.sinc (p * R)` (equal to
   `sin(p * R) / (π * p)` for `p ≠ 0`, `R / π` at `p = 0`, and `(2π)⁻¹ ∫_{-R}^R exp(-i p x) dx`
   for all `R, p : ℝ`, `sincKernel_eq_fourier_window`). Proves:
   - the Lorentzian Fourier transform `∫ p : ℝ, (mK / (p² + mK²)) * cos(p * x) = π * exp(-mK * |x|)`
     (and complex form) for all `mK > 0` and `x : ℝ` via Mathlib's `Continuous.fourierInv_fourier_eq`
     (`lorentzian_fourier_integral`, `lorentzian_fourier_complex`);
   - for all `mK > 0` and `R : ℝ`, `p ↦ (mK² / (p² + mK²)) * sincKernel R p` is Lebesgue
     integrable (`integrable_massive_sinc`) and satisfies via Fubini's theorem
     `∫ p : ℝ, (mK² / (p² + mK²)) * sincKernel R p = (mK / 2) * ∫ x in (-R)..R, exp(-mK * |x|)`
     (`integral_massive_sinc_eq_spatial`), giving `= 1 - exp(-mK * R)` for `R ≥ 0`
     (`integral_massive_sinc_eq_pos`) and
     `sharpSusceptibility χ₀ R mK = χ₀ * (1 - ∫ p, (mK² / (p² + mK²)) * sincKernel R p)` for all
     `χ₀ : ℝ` (`sharpSusceptibility_eq_fourier_decomposed`);
   - by contrast, neither `sincKernel R` nor `p ↦ (p² / (p² + mK²)) * sincKernel R p` is in
     `L¹(ℝ)` for `R > 0`, `mK > 0` (`not_integrable_sincKernel`, `not_integrable_correlator_sinc`),
     so the unsubtracted momentum integral converges only conditionally as a symmetric improper
     limit: via a Fubini proof of the Dirichlet sine integral
     `|∫ u in 0..M, Real.sinc u - π / 2| ≤ 3 / (2 * M)` for `M > 0`
     (`abs_integral_sinc_sub_pi_div_two_le`),
     proves `∫ p in (-M)..M, sincKernel R p → 1` and
     `χ₀ * ∫ p in (-M)..M, (p² / (p² + mK²)) * sincKernel R p → sharpSusceptibility χ₀ R mK = χ₀ * exp(-mK * R)`
     as `M → +∞` for `R > 0, mK > 0` (`tendsto_sharpSusceptibility_fourier_improper`), whereas
     at `R = 0`, `sincKernel 0 p = 0` (`sincKernel_zero_radius`) and the improper Fourier integral
     tends to `0` as `M → +∞` for all `χ₀, mK : ℝ` (`tendsto_fourier_improper_zero_radius`).

3. **Direct comparison against `T001-199`'s 4D Gaussian window (Section 3):**
   Comparing `sharpShape u = exp(-u)` against `T001_199.susceptibilityShape (u² / 4)` (where
   `u = R * m_K > 0`, `z = u² / 4 = R² m_K² / 4 > 0`):
   - **Global strict dominance (no crossing on `(0, +∞)`):** proves the exact convex lower bound
     `(1 + z)⁻¹ < T001_199.susceptibilityShape z` for all `z > 0`
     (`susceptibilityShape_gt_inv_one_add`), yielding
     `sharpShape u < (1 + u² / 4)⁻¹ < T001_199.susceptibilityShape (u² / 4)` for every `u > 0`
     (`sharpShape_lt_gaussianShape`), and hence
     `sharpSusceptibility χ₀ R mK < T001_199.gaussianSusceptibility χ₀ R mK` for all
     `χ₀ > 0, R > 0, mK > 0` (`sharpSusceptibility_lt_gaussianSusceptibility`);
   - **Small-radius and super-polynomial large-radius ratio limits:**
     `sharpShape u / susceptibilityShape (u² / 4) → 1` as `u → 0⁺`
     (`tendsto_sharpShape_div_gaussianShape_zero_right`), whereas for **every** `p : ℕ`,
     `u ^ p * (sharpShape u / susceptibilityShape (u² / 4)) → 0` as `u → +∞`
     (`tendsto_pow_mul_sharpShape_div_gaussianShape_atTop`), and for `χ₀ ≠ 0, mK > 0`,
     `sharpSusceptibility χ₀ R mK / gaussianSusceptibility χ₀ R mK → 0` as `R → +∞`
     (`tendsto_sharpSusceptibility_div_gaussianSusceptibility_atTop`);
   - **Direct algebraic-tail vs exponential-tail contrast (`tendsto_sharp_vs_gaussian_tail_atTop`):**
     for every `χ₀ : ℝ` and `mK > 0`, as `R → +∞`,
     `R² * mK² * sharpSusceptibility χ₀ R mK → 0` whereas
     `R² * mK² * T001_199.gaussianSusceptibility χ₀ R mK → 8 * χ₀` (matching `2 / z = 8 / (R² m_K²)`).

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L1106-L1135` (`#EQ-98`, `#EQ-99`, `#CLAIM-132`..`#CLAIM-135`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.StrongCP.Extensions.T001_204

noncomputable section

open Real Filter Topology Set Finset MeasureTheory
open scoped Real BigOperators ENNReal FourierTransform Complex

/-! ## Section 1: 1D sharp-window susceptibility in position space -/

/-- Exact 1D sharp-window susceptibility on `[-R, R]`, motivated (for `m_K > 0`) by the
decomposition `p² / (p² + m_K²) = 1 - m_K² / (p² + m_K²)` and the 1D massive propagator
`(m_K / 2) * exp(-m_K * |x|)` and defined for all `χ₀, R, mK : ℝ` by
`sharpSusceptibility χ₀ R mK = χ₀ * (1 - (mK / 2) * ∫ x in (-R)..R, exp(-mK * |x|))`. -/
def sharpSusceptibility (χ₀ R mK : ℝ) : ℝ :=
  χ₀ * (1 - (mK / 2) * ∫ x in (-R)..R, Real.exp (-mK * |x|))

/-- Dimensionless 1D sharp-window shape function `u ↦ exp(-u)` (`u = m_K * R`). -/
def sharpShape (u : ℝ) : ℝ := Real.exp (-u)

/-- Elementary 1D integral `∫ x in 0..R, exp(-mK * x) = (1 - exp(-mK * R)) / mK` for `mK ≠ 0`. -/
theorem integral_zero_to_R_exp_neg_mul {mK : ℝ} (hmK : mK ≠ 0) (R : ℝ) :
    (∫ x in (0 : ℝ)..R, Real.exp (-mK * x)) = (1 - Real.exp (-mK * R)) / mK := by
  let F : ℝ → ℝ := fun x => -Real.exp (-mK * x) / mK
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R, HasDerivAt F (Real.exp (-mK * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -mK * t) (-mK) x := by
      simpa using (hasDerivAt_id x).const_mul (-mK)
    have h2 : HasDerivAt F (-(Real.exp (-mK * x) * (-mK)) / mK) x :=
      ((h1.exp).neg).div_const mK
    refine h2.congr_deriv ?_
    field_simp [hmK]
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-mK * x)) volume 0 R :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-mK * x)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero]
  ring

/-- Exact 1D symmetric Yukawa integral on `[-R, R]` for `R ≥ 0` and `mK ≠ 0`:
`∫ x in (-R)..R, exp(-mK * |x|) = 2 * (1 - exp(-mK * R)) / mK`. -/
theorem integral_exp_neg_mul_abs {mK : ℝ} (hmK : mK ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in (-R)..R, Real.exp (-mK * |x|)) = 2 * (1 - Real.exp (-mK * R)) / mK := by
  have hcont : Continuous fun x : ℝ => Real.exp (-mK * |x|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
  have hpos : (∫ x in (0 : ℝ)..R, Real.exp (-mK * |x|)) =
      ∫ x in (0 : ℝ)..R, Real.exp (-mK * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le hR] at hx
    rw [abs_of_nonneg hx.1]
  have hneg : (∫ x in (-R)..(0 : ℝ), Real.exp (-mK * |x|)) =
      ∫ x in (0 : ℝ)..R, Real.exp (-mK * x) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
      (f := fun x : ℝ => Real.exp (-mK * |x|))
    simp only [neg_zero, abs_neg] at hcomp
    rw [← hcomp, hpos]
  rw [hneg, hpos, integral_zero_to_R_exp_neg_mul hmK R]
  ring

/-- **Exact closed-form evaluation of `sharpSusceptibility` for all `R ≥ 0` and all `mK, χ₀ : ℝ`:**
`sharpSusceptibility χ₀ R mK = χ₀ * exp(-mK * R)` (including `mK = 0` and `R = 0`). -/
theorem sharpSusceptibility_eq_exp (χ₀ mK : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    sharpSusceptibility χ₀ R mK = χ₀ * Real.exp (-mK * R) := by
  unfold sharpSusceptibility
  by_cases hmK : mK = 0
  · subst hmK
    simp
  · rw [integral_exp_neg_mul_abs hmK hR]
    congr 1
    field_simp [hmK]
    ring

/-- Equivalent shape-function form for `R ≥ 0`:
`sharpSusceptibility χ₀ R mK = χ₀ * sharpShape (mK * R)`. -/
theorem sharpSusceptibility_eq_shape (χ₀ mK : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    sharpSusceptibility χ₀ R mK = χ₀ * sharpShape (mK * R) := by
  rw [sharpSusceptibility_eq_exp χ₀ mK hR]
  unfold sharpShape
  congr 2; ring

/-- Massless boundary case (`mK = 0`): `sharpSusceptibility χ₀ R 0 = χ₀` for every `χ₀, R : ℝ`. -/
theorem sharpSusceptibility_massless (χ₀ R : ℝ) :
    sharpSusceptibility χ₀ R 0 = χ₀ := by
  unfold sharpSusceptibility
  simp

/-- Zero-radius boundary case (`R = 0`): `sharpSusceptibility χ₀ 0 mK = χ₀` for every `χ₀, mK : ℝ`. -/
theorem sharpSusceptibility_zero_radius (χ₀ mK : ℝ) :
    sharpSusceptibility χ₀ 0 mK = χ₀ := by
  simpa using sharpSusceptibility_eq_exp χ₀ mK le_rfl

/-- Oriented-interval negative-radius case (`R ≤ 0`):
`sharpSusceptibility χ₀ R mK = χ₀ * (2 - exp(mK * R))`. -/
theorem sharpSusceptibility_neg_radius (χ₀ mK : ℝ) {R : ℝ} (hR : R ≤ 0) :
    sharpSusceptibility χ₀ R mK = χ₀ * (2 - Real.exp (mK * R)) := by
  unfold sharpSusceptibility
  rw [intervalIntegral.integral_symm R (-R)]
  by_cases hmK : mK = 0
  · subst hmK; simp; ring
  · have hpos : 0 ≤ -R := neg_nonneg.mpr hR
    have hrew : (∫ x in R..(-R), Real.exp (-mK * |x|)) =
        ∫ x in (-(-R))..(-R), Real.exp (-mK * |x|) := by rw [neg_neg]
    rw [hrew, integral_exp_neg_mul_abs hmK hpos]
    congr 1
    have hexp : -mK * -R = mK * R := by ring
    rw [hexp]
    field_simp [hmK]
    ring

/-- Strict positivity and `< 1` bound for `sharpShape u = exp(-u)` on `(0, +∞)`. -/
theorem sharpShape_bounds {u : ℝ} (hu : 0 < u) :
    0 < sharpShape u ∧ sharpShape u < 1 := by
  unfold sharpShape
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)⟩

/-- `sharpShape` is strictly decreasing on `ℝ`. -/
theorem sharpShape_strictAnti : StrictAnti sharpShape := fun _ _ hlt =>
  Real.exp_lt_exp.mpr (neg_lt_neg hlt)

/-- Small-argument limit: `sharpShape u → 1` as `u → 0⁺`. -/
theorem tendsto_sharpShape_zero_right :
    Tendsto sharpShape (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hc : Continuous sharpShape := by unfold sharpShape; fun_prop
  have ht : Tendsto sharpShape (𝓝 (0 : ℝ)) (𝓝 (sharpShape 0)) := hc.continuousAt.tendsto
  simpa [sharpShape] using ht.mono_left nhdsWithin_le_nhds

/-- Large-argument limit: `sharpShape u → 0` as `u → +∞`. -/
theorem tendsto_sharpShape_atTop :
    Tendsto sharpShape atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero

/-- Small-radius limit (`R * m_K → 0⁺`, `#CLAIM-135`): for fixed `mK > 0` and any `χ₀ : ℝ`,
`sharpSusceptibility χ₀ R mK → χ₀` as `R → 0⁺`. -/
theorem tendsto_sharpSusceptibility_small_R (χ₀ : ℝ) {mK : ℝ} (hmK : 0 < mK) :
    Tendsto (fun R : ℝ => sharpSusceptibility χ₀ R mK) (𝓝[>] (0 : ℝ)) (𝓝 χ₀) := by
  have hu : Tendsto (fun R : ℝ => mK * R) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun R : ℝ => mK * R) := by fun_prop
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact mem_Ioi.mpr (mul_pos hmK hR)
  have hcomp := (tendsto_sharpShape_zero_right.comp hu).const_mul χ₀
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (sharpSusceptibility_eq_shape χ₀ mK (le_of_lt hR)).symm

/-- Large-radius limit (`R * m_K → +∞`, `#CLAIM-135`): for fixed `mK > 0` and any `χ₀ : ℝ`,
`sharpSusceptibility χ₀ R mK → 0` as `R → +∞`. -/
theorem tendsto_sharpSusceptibility_large_R (χ₀ : ℝ) {mK : ℝ} (hmK : 0 < mK) :
    Tendsto (fun R : ℝ => sharpSusceptibility χ₀ R mK) atTop (𝓝 0) := by
  have hu : Tendsto (fun R : ℝ => mK * R) atTop atTop :=
    Tendsto.const_mul_atTop hmK tendsto_id
  have hcomp := (tendsto_sharpShape_atTop.comp hu).const_mul χ₀
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
  exact (sharpSusceptibility_eq_shape χ₀ mK hR).symm

/-- Massless limit at fixed `R > 0`: `sharpSusceptibility χ₀ R mK → χ₀` as `mK → 0⁺`,
contrasting with `tendsto_sharpSusceptibility_large_R` (non-commuting limit order for `χ₀ ≠ 0`). -/
theorem tendsto_sharpSusceptibility_massless_limit (χ₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun mK : ℝ => sharpSusceptibility χ₀ R mK) (𝓝[>] (0 : ℝ)) (𝓝 χ₀) := by
  have hu : Tendsto (fun mK : ℝ => mK * R) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun mK : ℝ => mK * R) := by fun_prop
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with mK hmK
      exact mem_Ioi.mpr (mul_pos hmK hR)
  have hcomp := (tendsto_sharpShape_zero_right.comp hu).const_mul χ₀
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with mK _
  exact (sharpSusceptibility_eq_shape χ₀ mK hR.le).symm

/-! ## Section 2: Equivalent 1D Fourier / sinc-kernel representation and Dirichlet integral -/

/-- Continuous 1D sharp-window Fourier kernel `(2π)⁻¹ ∫_{-R}^R e^{-i p x} dx = (R / π) * sinc(p * R)`,
equal to `sin(p * R) / (π * p)` for `p ≠ 0` and `R / π` at `p = 0`. -/
def sincKernel (R p : ℝ) : ℝ :=
  (R / Real.pi) * Real.sinc (p * R)

theorem sincKernel_zero (R : ℝ) : sincKernel R 0 = R / Real.pi := by
  simp [sincKernel]

theorem sincKernel_zero_radius (p : ℝ) : sincKernel 0 p = 0 := by
  simp [sincKernel]

theorem sincKernel_eq_sin_div (R : ℝ) {p : ℝ} (hp : p ≠ 0) :
    sincKernel R p = Real.sin (p * R) / (Real.pi * p) := by
  unfold sincKernel
  by_cases hR : R = 0
  · subst hR; simp
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hp hR)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hp, hR, hpi]

theorem continuous_sincKernel (R : ℝ) : Continuous (sincKernel R) := by
  unfold sincKernel
  fun_prop

theorem abs_sincKernel_le (R p : ℝ) : |sincKernel R p| ≤ |R| / Real.pi := by
  unfold sincKernel
  rw [abs_mul, abs_div, abs_of_pos Real.pi_pos]
  calc
    |R| / Real.pi * |Real.sinc (p * R)| ≤ |R| / Real.pi * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (div_nonneg (abs_nonneg R) Real.pi_pos.le)
    _ = |R| / Real.pi := mul_one _

theorem sincKernel_neg_right (R p : ℝ) : sincKernel R (-p) = sincKernel R p := by
  unfold sincKernel
  rw [neg_mul, Real.sinc_neg]

theorem sincKernel_neg_left (R p : ℝ) : sincKernel (-R) p = -sincKernel R p := by
  unfold sincKernel
  rw [mul_neg, Real.sinc_neg]
  ring

/-- Real cosine-integral identity for `sincKernel R p` (all `R, p : ℝ`):
`(2 * π)⁻¹ * ∫ x in (-R)..R, cos(p * x) = sincKernel R p`. -/
theorem sincKernel_eq_cos_integral (R p : ℝ) :
    (2 * Real.pi)⁻¹ * (∫ x in (-R)..R, Real.cos (p * x)) = sincKernel R p := by
  by_cases hp : p = 0
  · subst hp
    simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      sincKernel_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  · have hderiv : ∀ x ∈ Set.uIcc (-R) R,
        HasDerivAt (fun t : ℝ => Real.sin (p * t) / p) (Real.cos (p * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => p * t) p x := by
        simpa using (hasDerivAt_id x).const_mul p
      refine ((h1.sin).div_const p).congr_deriv ?_
      field_simp [hp]
    have hint : IntervalIntegrable (fun x : ℝ => Real.cos (p * x)) volume (-R) R :=
      (by fun_prop : Continuous fun x : ℝ => Real.cos (p * x)).intervalIntegrable (-R) R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sincKernel_eq_sin_div R hp]
    rw [mul_neg, Real.sin_neg]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hp, hpi]
    ring

/-- Complex Fourier-transform identity for the sharp window `[-R, R]` (all `R, p : ℝ`):
`(2π)⁻¹ * ∫ x in (-R)..R, exp(-i p x) = sincKernel R p`. -/
theorem sincKernel_eq_fourier_window (R p : ℝ) :
    ((2 * Real.pi : ℂ)⁻¹) *
        (∫ x in (-R)..R, Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) =
      (sincKernel R p : ℂ) := by
  have heuler :
      (fun x : ℝ => Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) =
        fun x : ℝ => ((Real.cos (p * x) : ℝ) : ℂ) - Complex.I * ((Real.sin (p * x) : ℝ) : ℂ) := by
    funext x
    have harg : -Complex.I * (p : ℂ) * (x : ℂ) = ((-(p * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcont_c : IntervalIntegrable (fun x : ℝ => ((Real.cos (p * x) : ℝ) : ℂ)) volume (-R) R :=
    (by fun_prop : Continuous fun x : ℝ => ((Real.cos (p * x) : ℝ) : ℂ)).intervalIntegrable (-R) R
  have hcont_s :
      IntervalIntegrable (fun x : ℝ => Complex.I * ((Real.sin (p * x) : ℝ) : ℂ)) volume (-R) R :=
    (by fun_prop : Continuous fun x : ℝ =>
      Complex.I * ((Real.sin (p * x) : ℝ) : ℂ)).intervalIntegrable (-R) R
  rw [heuler, intervalIntegral.integral_sub hcont_c hcont_s, intervalIntegral.integral_const_mul]
  have hsin_zero : (∫ x in (-R)..R, ((Real.sin (p * x) : ℝ) : ℂ)) = 0 := by
    have hreal : (∫ x in (-R)..R, Real.sin (p * x)) = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (a := -R) (b := R)
        (f := fun x : ℝ => Real.sin (p * x))
      rw [neg_neg] at hneg
      have hodd : (∫ x in (-R)..R, Real.sin (p * (-x))) = -∫ x in (-R)..R, Real.sin (p * x) := by
        simp_rw [mul_neg, Real.sin_neg]
        exact intervalIntegral.integral_neg
      linarith
    rw [intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  rw [hsin_zero, mul_zero, sub_zero, intervalIntegral.integral_ofReal]
  have hcast : ((2 * Real.pi : ℂ)⁻¹) * ((∫ x in (-R)..R, Real.cos (p * x) : ℝ) : ℂ) =
      (((2 * Real.pi)⁻¹ * ∫ x in (-R)..R, Real.cos (p * x) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, sincKernel_eq_cos_integral]

/-- Helper: `∫ x in Ioi 0, cexp (-(a + b * I) * x) = (a + b * I)⁻¹` for `a > 0` and `b : ℝ`. -/
theorem integral_Ioi_cexp_neg_complex {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x in Ioi (0 : ℝ), Complex.exp (-((a : ℂ) + (b : ℂ) * Complex.I) * (x : ℂ))) =
      ((a : ℂ) + (b : ℂ) * Complex.I)⁻¹ := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hz_re : 0 < z.re := by simp [z, ha]
  have hz_ne : z ≠ 0 := fun h0 => hz_re.ne' (by rw [h0, Complex.zero_re])
  let g : ℝ → ℂ := fun x => -(z⁻¹ * Complex.exp (-z * (x : ℂ)))
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (Complex.exp (-z * (x : ℂ))) x := fun x _ => by
    have h1 : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
    have h2 : HasDerivAt g (-(z⁻¹ * (Complex.exp (-z * (x : ℂ)) * (-z)))) x :=
      ((h1.cexp).const_mul z⁻¹).neg
    refine h2.congr_deriv ?_
    field_simp [hz_ne]
  have hnorm : ∀ x : ℝ, ‖Complex.exp (-z * (x : ℂ))‖ = Real.exp (-(a * x)) := fun x => by
    rw [Complex.norm_exp]
    congr 1
    simp [z]
  have hint : IntegrableOn (fun x : ℝ => Complex.exp (-z * (x : ℂ))) (Ioi (0 : ℝ)) := by
    refine (T001_199.integrableOn_exp_neg_mul_Ioi ha).mono'
      (by fun_prop : Continuous fun x : ℝ => Complex.exp (-z * (x : ℂ))).aestronglyMeasurable ?_
    filter_upwards with x
    exact (hnorm x).le
  have hlim : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun x : ℝ => ‖z⁻¹‖ * Real.exp (-(a * x))) atTop (𝓝 0) := by
      have ha_top : Tendsto (fun x : ℝ => a * x) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ha_top).const_mul ‖z⁻¹‖
      rw [mul_zero] at h2
      exact h2
    refine h1.congr fun x => ?_
    dsimp only [g]
    rw [norm_neg, norm_mul, hnorm]
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  simpa [g] using hres

/-- Integrability of `x ↦ exp(-a * |x|)` on `ℝ` for every `a > 0`. -/
theorem integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
  have hneg_int : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun (fun x hx => ?_) measurableSet_Iic
    rw [abs_of_nonpos hx]; ring_nf
  have hpos_int : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg_int.union hpos_int

/-- Exact Mathlib Fourier transform of `x ↦ exp(-a * |x|)` (`a > 0`):
`𝓕 (fun x => (Real.exp (-a * |x|) : ℂ)) ξ = 2 * a / ((2 * π * ξ)² + a²)`. -/
theorem fourier_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (𝓕 (fun x : ℝ => (Real.exp (-a * |x|) : ℂ))) ξ =
      (((2 * a) / ((2 * Real.pi * ξ) ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h_integrable :
      Integrable (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Real.exp (-a * |x|) : ℂ)) (volume : Measure ℝ) := by
    refine (integrable_exp_neg_mul_abs ha).mono' (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (Real.exp (-a * |x|) : ℂ)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hphase : ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ) =
          ((-(2 * Real.pi * x * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, one_mul]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h_eq_mul :
      (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) •
          (Real.exp (-a * |x|) : ℂ)) =
      ∫ x : ℝ, Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Real.exp (-a * |x|) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [smul_eq_mul]; congr 2; push_cast; ring
  rw [h_eq_mul]
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic h_integrable
  rw [Set.compl_Iic] at hsplit
  rw [← hsplit]
  have hIoi_eval :
      (∫ x in Ioi (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (Real.exp (-a * |x|) : ℂ)) =
        ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)⁻¹ := by
    rw [← integral_Ioi_cexp_neg_complex ha (2 * Real.pi * ξ)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hIic_eval :
      (∫ x in Iic (0 : ℝ), Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (Real.exp (-a * |x|) : ℂ)) =
        ((a : ℂ) + ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I)⁻¹ := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ)
      (fun x : ℝ => Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Real.exp (-a * |x|) : ℂ))
    rw [neg_zero] at hcomp
    rw [← hcomp, ← integral_Ioi_cexp_neg_complex ha (-(2 * Real.pi * ξ))]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_neg, abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hIic_eval, hIoi_eval]
  have h1' : (a : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre; linarith
  have h2' : (a : ℂ) - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre; linarith
  have hnorm1 : ((a : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) =
      (a : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I := by push_cast; ring
  have hnorm2 : ((a : ℂ) + ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) =
      (a : ℂ) - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I := by push_cast; ring
  have hprod :
      ((a : ℂ) - 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) *
        ((a : ℂ) + 2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I) =
      (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 + (a : ℂ) ^ 2 := by
    linear_combination -(2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ 2 * Complex.I_sq
  rw [hnorm1, hnorm2]
  push_cast
  rw [← hprod]
  field_simp [h1', h2']
  ring

/-- **1D Lorentzian / Cauchy Fourier transform** (complex form, via Fourier inversion):
for all `mK > 0` and `x : ℝ`,
`∫ p : ℝ, (mK / (p² + mK²)) * exp(-i p x) = π * exp(-mK * |x|)`. -/
theorem lorentzian_fourier_complex {mK : ℝ} (hmK : 0 < mK) (x : ℝ) :
    (∫ p : ℝ, ((mK / (p ^ 2 + mK ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) =
      ((Real.pi * Real.exp (-mK * |x|) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun y => (Real.exp (-mK * |y|) : ℂ)
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_int : Integrable f volume := (integrable_exp_neg_mul_abs hmK).ofReal
  have hFf_eq : 𝓕 f = fun ξ : ℝ => (((2 * mK) / ((2 * Real.pi * ξ) ^ 2 + mK ^ 2) : ℝ) : ℂ) :=
    funext (fourier_exp_neg_mul_abs hmK)
  have hFf_int : Integrable (𝓕 f) volume := by
    rw [hFf_eq]
    have hbase : Integrable (fun ξ : ℝ => (1 + ((2 * Real.pi / mK) * ξ) ^ 2)⁻¹) volume :=
      integrable_inv_one_add_mul_sq (by positivity : (2 * Real.pi / mK) ≠ 0)
    have hreal : Integrable (fun ξ : ℝ => (2 * mK) / ((2 * Real.pi * ξ) ^ 2 + mK ^ 2)) volume := by
      refine (hbase.const_mul (2 / mK)).congr (Filter.Eventually.of_forall fun ξ => ?_)
      dsimp only
      have hmK_ne : mK ≠ 0 := hmK.ne'
      have hden1 : (2 * Real.pi * ξ) ^ 2 + mK ^ 2 ≠ 0 := by positivity
      have hden2 : 1 + (2 * Real.pi / mK * ξ) ^ 2 ≠ 0 := by positivity
      field_simp [hmK_ne, hden1, hden2]
      ring
    exact hreal.ofReal
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) (-x)
  dsimp only [f] at hinv
  rw [abs_neg, hFf_eq, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
    neg_neg] at hinv
  have hsub := Measure.integral_comp_mul_left
    (g := fun p : ℝ =>
      Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (((2 * mK) / (p ^ 2 + mK ^ 2) : ℝ) : ℂ))
    (2 * Real.pi)
  have hlhs_eq :
      (∫ ξ : ℝ,
          Complex.exp (-Complex.I * ((2 * Real.pi * ξ : ℝ) : ℂ) * (x : ℂ)) *
            (((2 * mK) / ((2 * Real.pi * ξ) ^ 2 + mK ^ 2) : ℝ) : ℂ)) =
        (Real.exp (-mK * |x|) : ℂ) := by
    rw [← hinv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    push_cast; ring
  rw [hlhs_eq, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)] at hsub
  have hrew :
      (∫ p : ℝ, ((mK / (p ^ 2 + mK ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) =
        ((2 : ℂ)⁻¹) * ∫ p : ℝ,
          Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (((2 * mK) / (p ^ 2 + mK ^ 2) : ℝ) : ℂ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    push_cast; ring
  rw [hrew]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hval :
      (∫ p : ℝ,
          Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (((2 * mK) / (p ^ 2 + mK ^ 2) : ℝ) : ℂ)) =
        ((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-mK * |x|) : ℂ) := by
    have hsmul : ((2 * Real.pi)⁻¹ : ℝ) •
        (∫ p : ℝ,
          Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (((2 * mK) / (p ^ 2 + mK ^ 2) : ℝ) : ℂ)) =
        (Real.exp (-mK * |x|) : ℂ) := hsub.symm
    rw [Complex.real_smul] at hsmul
    calc
      (∫ p : ℝ,
          Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) * (((2 * mK) / (p ^ 2 + mK ^ 2) : ℝ) : ℂ))
          = ((2 * Real.pi : ℝ) : ℂ) * ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
              ∫ p : ℝ,
                Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) *
                  (((2 * mK) / (p ^ 2 + mK ^ 2) : ℝ) : ℂ)) := by
            rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity),
              Complex.ofReal_one, one_mul]
      _ = ((2 * Real.pi : ℝ) : ℂ) * (Real.exp (-mK * |x|) : ℂ) := by rw [hsmul]
  rw [hval]
  push_cast; ring

/-- Integrability of the Lorentzian density `p ↦ mK / (p² + mK²)` on `ℝ` for `mK > 0`. -/
theorem integrable_lorentzian {mK : ℝ} (hmK : 0 < mK) :
    Integrable (fun p : ℝ => mK / (p ^ 2 + mK ^ 2)) volume := by
  have hbase : Integrable (fun p : ℝ => (1 + ((1 / mK) * p) ^ 2)⁻¹) volume :=
    integrable_inv_one_add_mul_sq (by positivity : (1 / mK) ≠ 0)
  refine (hbase.const_mul (1 / mK)).congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  have hmK_ne : mK ≠ 0 := hmK.ne'
  have hd1 : p ^ 2 + mK ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + (1 / mK * p) ^ 2 ≠ 0 := by positivity
  field_simp [hmK_ne, hd1, hd2]
  ring

/-- **1D Lorentzian / Cauchy cosine integral** (real form):
for all `mK > 0` and `x : ℝ`,
`∫ p : ℝ, (mK / (p² + mK²)) * cos(p * x) = π * exp(-mK * |x|)`. -/
theorem lorentzian_fourier_integral {mK : ℝ} (hmK : 0 < mK) (x : ℝ) :
    (∫ p : ℝ, (mK / (p ^ 2 + mK ^ 2)) * Real.cos (p * x)) = Real.pi * Real.exp (-mK * |x|) := by
  have hc := congrArg Complex.re (lorentzian_fourier_complex hmK x)
  rw [Complex.ofReal_re] at hc
  have hcont : Continuous (fun p : ℝ =>
      ((mK / (p ^ 2 + mK ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) :=
    (Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) fun p => (by positivity : p ^ 2 + mK ^ 2 ≠ 0))).mul
      (by fun_prop)
  have hint : Integrable (fun p : ℝ =>
      ((mK / (p ^ 2 + mK ^ 2) : ℝ) : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) volume := by
    refine (integrable_lorentzian hmK).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < mK / (p ^ 2 + mK ^ 2))]
    have hphase : ‖Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))‖ = 1 := by
      have harg : -Complex.I * (p : ℂ) * (x : ℂ) = ((-(p * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, mul_one]
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hc
  rw [← hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Complex.reCLM_apply]
  have harg : -Complex.I * (p : ℂ) * (x : ℂ) = ((-(p * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- Integrability of the massive-remainder Fourier integrand
`p ↦ (mK² / (p² + mK²)) * sincKernel R p` on `ℝ` for all `mK > 0` and `R : ℝ`. -/
theorem integrable_massive_sinc {mK : ℝ} (hmK : 0 < mK) (R : ℝ) :
    Integrable (fun p : ℝ => (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) volume := by
  have hdom : Integrable (fun p : ℝ => (mK * (|R| / Real.pi)) * (mK / (p ^ 2 + mK ^ 2))) volume :=
    (integrable_lorentzian hmK).const_mul _
  refine hdom.mono' ?_ ?_
  · exact ((continuous_const.div (by fun_prop) fun p => (by positivity : p ^ 2 + mK ^ 2 ≠ 0)).mul
      (continuous_sincKernel R)).aestronglyMeasurable
  · filter_upwards with p
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < mK ^ 2 / (p ^ 2 + mK ^ 2))]
    calc
      mK ^ 2 / (p ^ 2 + mK ^ 2) * |sincKernel R p|
          ≤ mK ^ 2 / (p ^ 2 + mK ^ 2) * (|R| / Real.pi) :=
        mul_le_mul_of_nonneg_left (abs_sincKernel_le R p) (by positivity)
      _ = mK * (|R| / Real.pi) * (mK / (p ^ 2 + mK ^ 2)) := by ring

/-- **Fubini bridge between Fourier space and position space** (all `mK > 0`, all `R : ℝ`):
`∫ p : ℝ, (mK² / (p² + mK²)) * sincKernel R p = (mK / 2) * ∫ x in (-R)..R, exp(-mK * |x|)`. -/
theorem integral_massive_sinc_eq_spatial {mK : ℝ} (hmK : 0 < mK) (R : ℝ) :
    (∫ p : ℝ, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) =
      (mK / 2) * ∫ x in (-R)..R, Real.exp (-mK * |x|) := by
  suffices hnonneg : ∀ L : ℝ, 0 ≤ L →
      (∫ p : ℝ, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel L p) =
        (mK / 2) * ∫ x in (-L)..L, Real.exp (-mK * |x|) by
    rcases le_total 0 R with hR | hR
    · exact hnonneg R hR
    · have h1 := hnonneg (-R) (neg_nonneg.mpr hR)
      simp_rw [sincKernel_neg_left, mul_neg] at h1
      rw [integral_neg, neg_neg] at h1
      rw [intervalIntegral.integral_symm R (-R)]
      linarith
  intro L hL
  have hL_le : -L ≤ L := by linarith
  let h : ℝ → ℝ → ℝ := fun p x =>
    (mK / (2 * Real.pi)) * ((mK / (p ^ 2 + mK ^ 2)) * Real.cos (p * x))
  have hh_int : Integrable (Function.uncurry h) (volume.prod (volume.restrict (Ioc (-L) L))) := by
    have hf1 : Integrable (fun p : ℝ => (mK / (2 * Real.pi)) * (mK / (p ^ 2 + mK ^ 2))) volume :=
      (integrable_lorentzian hmK).const_mul _
    have hf2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (-L) L)) :=
      integrable_const (1 : ℝ)
    have hprod := hf1.mul_prod hf2
    refine hprod.mono' ?_ ?_
    · exact (by
        refine continuous_const.mul ((continuous_const.div (by fun_prop) fun q : ℝ × ℝ =>
          (by positivity : q.1 ^ 2 + mK ^ 2 ≠ 0)).mul (by fun_prop)) :
          Continuous (Function.uncurry h)).aestronglyMeasurable
    · filter_upwards with q
      dsimp only [Function.uncurry, h]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_one,
        abs_of_pos (by positivity : 0 < mK / (2 * Real.pi)),
        abs_of_pos (by positivity : 0 < mK / (q.1 ^ 2 + mK ^ 2))]
      calc
        mK / (2 * Real.pi) * (mK / (q.1 ^ 2 + mK ^ 2) * |Real.cos (q.1 * q.2)|)
            ≤ mK / (2 * Real.pi) * (mK / (q.1 ^ 2 + mK ^ 2) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)) (by positivity)
        _ = mK / (2 * Real.pi) * (mK / (q.1 ^ 2 + mK ^ 2)) := by rw [mul_one]
  have hswap := MeasureTheory.integral_integral_swap hh_int
  have hlhs :
      (∫ p : ℝ, ∫ x in Ioc (-L) L, h p x) =
        ∫ p : ℝ, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel L p := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [h]
    rw [← intervalIntegral.integral_of_le hL_le]
    have hpull :
        (∫ x in (-L)..L, (mK / (2 * Real.pi)) * ((mK / (p ^ 2 + mK ^ 2)) * Real.cos (p * x))) =
          (mK ^ 2 / (p ^ 2 + mK ^ 2)) * ((2 * Real.pi)⁻¹ * ∫ x in (-L)..L, Real.cos (p * x)) := by
      have hfac :
          (fun x : ℝ => (mK / (2 * Real.pi)) * ((mK / (p ^ 2 + mK ^ 2)) * Real.cos (p * x))) =
            fun x : ℝ => ((mK ^ 2 / (p ^ 2 + mK ^ 2)) * (2 * Real.pi)⁻¹) * Real.cos (p * x) := by
        funext x; ring
      rw [hfac, intervalIntegral.integral_const_mul, mul_assoc]
    rw [hpull, sincKernel_eq_cos_integral]
  have hrhs :
      (∫ x in Ioc (-L) L, ∫ p : ℝ, h p x) =
        (mK / 2) * ∫ x in (-L)..L, Real.exp (-mK * |x|) := by
    rw [← intervalIntegral.integral_of_le hL_le]
    have hinner : ∀ x : ℝ, (∫ p : ℝ, h p x) = (mK / 2) * Real.exp (-mK * |x|) := fun x => by
      dsimp only [h]
      rw [integral_const_mul, lorentzian_fourier_integral hmK x]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]
    simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul]
  rw [← hlhs, hswap, hrhs]

/-- Exact evaluation of the massive-remainder sinc integral for `mK > 0, R ≥ 0`:
`∫ p : ℝ, (mK² / (p² + mK²)) * sincKernel R p = 1 - exp(-mK * R)`. -/
theorem integral_massive_sinc_eq_pos {mK R : ℝ} (hmK : 0 < mK) (hR : 0 ≤ R) :
    (∫ p : ℝ, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) = 1 - Real.exp (-mK * R) := by
  rw [integral_massive_sinc_eq_spatial hmK R, integral_exp_neg_mul_abs hmK.ne' hR]
  field_simp [hmK.ne']

/-- **Decomposed Fourier representation of `sharpSusceptibility`** (all `mK > 0` and all `R : ℝ`):
`sharpSusceptibility χ₀ R mK = χ₀ * (1 - ∫ p : ℝ, (mK² / (p² + mK²)) * sincKernel R p)`. -/
theorem sharpSusceptibility_eq_fourier_decomposed (χ₀ R : ℝ) {mK : ℝ} (hmK : 0 < mK) :
    sharpSusceptibility χ₀ R mK =
      χ₀ * (1 - ∫ p : ℝ, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) := by
  rw [integral_massive_sinc_eq_spatial hmK R]
  rfl

/-- Non-integrability of `sincKernel R` on `ℝ` for every `R > 0` (the harmonic-series lower bound
on `[nπ/R, (n+1)π/R]` diverges). -/
theorem not_integrable_sincKernel {R : ℝ} (hR : 0 < R) :
    ¬ Integrable (sincKernel R) volume := by
  intro hint
  have hnorm_int : Integrable (fun p : ℝ => |sincKernel R p|) volume := hint.norm
  have hbound : ∀ N : ℕ,
      (2 / Real.pi ^ 2) * ∑ n ∈ Finset.range N, ((n + 2 : ℝ)⁻¹) ≤
        ∫ p : ℝ, |sincKernel R p| := fun N => by
    have hstep : ∀ n : ℕ,
        (2 / Real.pi ^ 2) * ((n + 2 : ℝ)⁻¹) ≤
          ∫ p in Ioc (((n + 1 : ℕ) : ℝ) * Real.pi / R) (((n + 2 : ℕ) : ℝ) * Real.pi / R),
            |sincKernel R p| := fun n => by
      set a_n : ℝ := ((n + 1 : ℕ) : ℝ) * Real.pi / R
      set b_n : ℝ := ((n + 2 : ℕ) : ℝ) * Real.pi / R
      have hab : a_n ≤ b_n := by
        dsimp only [a_n, b_n]
        gcongr; norm_num
      have ha_pos : 0 < a_n := by dsimp only [a_n]; positivity
      have hb_pos : 0 < b_n := lt_of_lt_of_le ha_pos hab
      rw [← intervalIntegral.integral_of_le hab]
      have hlower :
          (∫ p in a_n..b_n, (Real.pi * b_n)⁻¹ * |Real.sin (p * R)|) ≤
            ∫ p in a_n..b_n, |sincKernel R p| := by
        refine intervalIntegral.integral_mono_on hab
          ((by fun_prop : Continuous fun p : ℝ => (Real.pi * b_n)⁻¹ * |Real.sin (p * R)|).intervalIntegrable _ _)
          ((continuous_sincKernel R).abs.intervalIntegrable _ _) fun p hp => ?_
        have hp_pos : 0 < p := lt_of_lt_of_le ha_pos hp.1
        rw [sincKernel_eq_sin_div R hp_pos.ne', abs_div, abs_of_pos (mul_pos Real.pi_pos hp_pos),
          div_eq_inv_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact inv_anti₀ (mul_pos Real.pi_pos hp_pos) (mul_le_mul_of_nonneg_left hp.2 Real.pi_pos.le)
      have hsin_int : (∫ p in a_n..b_n, |Real.sin (p * R)|) = 2 / R := by
        have hcomp := intervalIntegral.integral_comp_mul_right
          (f := fun u : ℝ => |Real.sin u|) (a := a_n) (b := b_n) hR.ne'
        have haR : a_n * R = ((n + 1 : ℕ) : ℝ) * Real.pi := by dsimp only [a_n]; field_simp [hR.ne']
        have hbR : b_n * R = ((n + 1 : ℕ) : ℝ) * Real.pi + Real.pi := by
          dsimp only [b_n]; push_cast; field_simp [hR.ne']; ring
        rw [haR, hbR] at hcomp
        have hshift := intervalIntegral.integral_comp_add_left
          (f := fun u : ℝ => |Real.sin u|) (a := (0 : ℝ)) (b := Real.pi) (((n + 1 : ℕ) : ℝ) * Real.pi)
        rw [add_zero] at hshift
        have habs_sin : ∀ u : ℝ, |Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi + u)| = |Real.sin u| := fun u => by
          rw [add_comm, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        simp_rw [habs_sin] at hshift
        have h0pi : (∫ u in (0 : ℝ)..Real.pi, |Real.sin u|) = 2 := by
          have heq : (∫ u in (0 : ℝ)..Real.pi, |Real.sin u|) =
              ∫ u in (0 : ℝ)..Real.pi, Real.sin u := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le Real.pi_pos.le] at hu
            exact abs_of_nonneg (Real.sin_nonneg_of_mem_Icc hu)
          rw [heq, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
        rw [h0pi] at hshift
        rw [← hshift, smul_eq_mul] at hcomp
        rw [hcomp, inv_mul_eq_div]
      rw [intervalIntegral.integral_const_mul, hsin_int] at hlower
      have hval : (Real.pi * b_n)⁻¹ * (2 / R) = (2 / Real.pi ^ 2) * ((n + 2 : ℝ)⁻¹) := by
        dsimp only [b_n]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
        push_cast
        field_simp [hpi, hR.ne', hn2]
      linarith
    have hsum_eq :
        (∑ n ∈ Finset.range N,
            ∫ p in Ioc (((n + 1 : ℕ) : ℝ) * Real.pi / R) (((n + 2 : ℕ) : ℝ) * Real.pi / R),
              |sincKernel R p|) =
          ∫ p in Ioc (Real.pi / R) (((N + 1 : ℕ) : ℝ) * Real.pi / R), |sincKernel R p| := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hle1 : Real.pi / R ≤ ((k + 1 : ℕ) : ℝ) * Real.pi / R := by
          have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
          calc
            Real.pi / R = 1 * (Real.pi / R) := (one_mul _).symm
            _ ≤ ((k + 1 : ℕ) : ℝ) * (Real.pi / R) :=
              mul_le_mul_of_nonneg_right hk (div_nonneg Real.pi_pos.le hR.le)
            _ = ((k + 1 : ℕ) : ℝ) * Real.pi / R := by ring
        have hle2 : ((k + 1 : ℕ) : ℝ) * Real.pi / R ≤ ((k + 2 : ℕ) : ℝ) * Real.pi / R := by
          gcongr; norm_num
        rw [← intervalIntegral.integral_of_le hle1, ← intervalIntegral.integral_of_le hle2,
          ← intervalIntegral.integral_of_le (hle1.trans hle2)]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((continuous_sincKernel R).abs.intervalIntegrable _ _)
          ((continuous_sincKernel R).abs.intervalIntegrable _ _)
    have hle_tot :
        (∫ p in Ioc (Real.pi / R) (((N + 1 : ℕ) : ℝ) * Real.pi / R), |sincKernel R p|) ≤
          ∫ p : ℝ, |sincKernel R p| :=
      setIntegral_le_integral hnorm_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    calc
      (2 / Real.pi ^ 2) * ∑ n ∈ Finset.range N, ((n + 2 : ℝ)⁻¹)
          = ∑ n ∈ Finset.range N, (2 / Real.pi ^ 2) * ((n + 2 : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ n ∈ Finset.range N,
            ∫ p in Ioc (((n + 1 : ℕ) : ℝ) * Real.pi / R) (((n + 2 : ℕ) : ℝ) * Real.pi / R),
              |sincKernel R p| := Finset.sum_le_sum fun n _ => hstep n
      _ = ∫ p in Ioc (Real.pi / R) (((N + 1 : ℕ) : ℝ) * Real.pi / R), |sincKernel R p| := hsum_eq
      _ ≤ ∫ p : ℝ, |sincKernel R p| := hle_tot
  -- Harmonic sum ∑_{n<N} (n+2)⁻¹ diverges to +∞, contradicting the finite upper bound
  have hdiv : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n + 2 : ℝ)⁻¹)) atTop atTop := by
    have hharm := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hshift : ∀ N : ℕ,
        (∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 1))) - 1 =
          ∑ n ∈ Finset.range N, ((n + 2 : ℝ)⁻¹) := fun N => by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, div_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast; rw [one_div]; congr 1; ring
    have h1 : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range (N + 1), (1 / ((n : ℝ) + 1))) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1 : ℝ) (hharm.comp (tendsto_add_atTop_nat 1))
    exact h1.congr hshift
  have hmul_div : Tendsto (fun N : ℕ => (2 / Real.pi ^ 2) * ∑ n ∈ Finset.range N, ((n + 2 : ℝ)⁻¹))
      atTop atTop :=
    Tendsto.const_mul_atTop (by positivity : 0 < 2 / Real.pi ^ 2) hdiv
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hmul_div ((∫ p : ℝ, |sincKernel R p|) + 1)).exists
  linarith [hbound N]

/-- **Non-integrability of the unsubtracted correlator-times-sinc integrand** (`mK > 0, R > 0`):
`p ↦ (p² / (p² + mK²)) * sincKernel R p` is NOT in `L¹(ℝ)`. In Mathlib, its Bochner integral
over `ℝ` therefore returns junk `0` rather than `exp(-mK * R)`; the equivalence with
`sharpSusceptibility` holds via the decomposed `L¹` remainder (`sharpSusceptibility_eq_fourier_decomposed`)
or via the symmetric improper limit `M → +∞` (`tendsto_sharpSusceptibility_fourier_improper`). -/
theorem not_integrable_correlator_sinc {mK R : ℝ} (hmK : 0 < mK) (hR : 0 < R) :
    ¬ Integrable (fun p : ℝ => (p ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) volume := by
  intro hint
  have hsum : Integrable (fun p : ℝ =>
      (p ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p +
        (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) volume :=
    hint.add (integrable_massive_sinc hmK R)
  have heq : (fun p : ℝ =>
      (p ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p +
        (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) = sincKernel R := by
    funext p
    have hden : p ^ 2 + mK ^ 2 ≠ 0 := by positivity
    field_simp [hden]
  rw [heq] at hsum
  exact not_integrable_sincKernel hR hsum

/-- Elementary closed-form integral `∫ u in 0..M, exp(-t * u) * sin u` for all `t, M : ℝ`. -/
theorem integral_exp_neg_mul_sin (t M : ℝ) :
    (∫ u in (0 : ℝ)..M, Real.exp (-t * u) * Real.sin u) =
      (1 + t ^ 2)⁻¹ - Real.exp (-t * M) * (t * Real.sin M + Real.cos M) / (1 + t ^ 2) := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun u =>
    -Real.exp (-t * u) * (t * Real.sin u + Real.cos u) / (1 + t ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) M, HasDerivAt F (Real.exp (-t * u) * Real.sin u) u := fun u _ => by
    have h1 : HasDerivAt (fun x : ℝ => -Real.exp (-t * x)) (t * Real.exp (-t * u)) u := by
      have ha : HasDerivAt (fun x : ℝ => -t * x) (-t) u := by
        simpa using (hasDerivAt_id u).const_mul (-t)
      refine (ha.exp.neg).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun x : ℝ => t * Real.sin x + Real.cos x)
        (t * Real.cos u - Real.sin u) u := by
      have hs : HasDerivAt (fun x : ℝ => t * Real.sin x) (t * Real.cos u) u :=
        (Real.hasDerivAt_sin u).const_mul t
      refine (hs.add (Real.hasDerivAt_cos u)).congr_deriv ?_; ring
    refine ((h1.mul h2).div_const (1 + t ^ 2)).congr_deriv ?_
    field_simp [hden]
    ring
  have hint : IntervalIntegrable (fun u : ℝ => Real.exp (-t * u) * Real.sin u) volume 0 M :=
    (by fun_prop : Continuous fun u : ℝ => Real.exp (-t * u) * Real.sin u).intervalIntegrable 0 M
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  rw [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hden]
  ring

/-- **Quantitative Dirichlet sine-integral bound** (via Fubini on `(0, M) × (0, ∞)`):
for every `M > 0`, `|∫ u in 0..M, Real.sinc u - π / 2| ≤ 3 / (2 * M)`. -/
theorem abs_integral_sinc_sub_pi_div_two_le {M : ℝ} (hM : 0 < M) :
    |(∫ u in (0 : ℝ)..M, Real.sinc u) - Real.pi / 2| ≤ 3 / (2 * M) := by
  let g : ℝ → ℝ → ℝ := fun u t => Real.exp (-t * u) * Real.sin u
  have hg_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc (0 : ℝ) M)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry g)
        ((volume.restrict (Ioc (0 : ℝ) M)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      (by fun_prop : Continuous (Function.uncurry g)).aestronglyMeasurable
    refine (MeasureTheory.integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu_pos : 0 < u := hu.1
      refine ((T001_199.integrableOn_exp_neg_mul_Ioi hu_pos).const_mul |Real.sin u|).mono'
        (by fun_prop : Continuous fun t : ℝ => g u t).aestronglyMeasurable ?_
      filter_upwards with t
      dsimp only [Function.uncurry, g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
      have : -t * u = -(u * t) := by ring
      rw [this]
    · have hinner_le : ∀ u ∈ Ioc (0 : ℝ) M,
          (∫ t in Ioi (0 : ℝ), ‖g u t‖) ≤ 1 := fun u hu => by
        have hu_pos : 0 < u := hu.1
        have hrew : (fun t : ℝ => ‖g u t‖) = fun t : ℝ => |Real.sin u| * Real.exp (-(u * t)) := by
          funext t; dsimp only [g]
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
          congr 2; ring
        rw [hrew, integral_const_mul, T001_199.integral_exp_neg_mul_Ioi hu_pos]
        calc
          |Real.sin u| * u⁻¹ ≤ |u| * u⁻¹ :=
            mul_le_mul_of_nonneg_right (Real.abs_sin_le_abs) (inv_nonneg.mpr hu_pos.le)
          _ = u * u⁻¹ := by rw [abs_of_pos hu_pos]
          _ = 1 := mul_inv_cancel₀ hu_pos.ne'
      have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioc (0 : ℝ) M)) :=
        integrable_const (1 : ℝ)
      refine hconst.mono' ?_ ?_
      · exact hmeas.norm.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hinner_le u hu
  have hswap := MeasureTheory.integral_integral_swap hg_int
  have hlhs : (∫ u in Ioc (0 : ℝ) M, ∫ t in Ioi (0 : ℝ), g u t) =
      ∫ u in (0 : ℝ)..M, Real.sinc u := by
    rw [intervalIntegral.integral_of_le hM.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu_pos : 0 < u := hu.1
    dsimp only [g]
    have hrew : (fun t : ℝ => Real.exp (-t * u) * Real.sin u) =
        fun t : ℝ => Real.sin u * Real.exp (-(u * t)) := by
      funext t; rw [mul_comm]; congr 2; ring
    rw [hrew, integral_const_mul, T001_199.integral_exp_neg_mul_Ioi hu_pos,
      Real.sinc_of_ne_zero hu_pos.ne', div_eq_mul_inv]
  have hrhs_inner : ∀ t : ℝ, (∫ u in Ioc (0 : ℝ) M, g u t) =
      (1 + t ^ 2)⁻¹ - Real.exp (-t * M) * (t * Real.sin M + Real.cos M) / (1 + t ^ 2) := fun t => by
    rw [← intervalIntegral.integral_of_le hM.le]
    exact integral_exp_neg_mul_sin t M
  let rem : ℝ → ℝ := fun t => Real.exp (-t * M) * (t * Real.sin M + Real.cos M) / (1 + t ^ 2)
  have hrem_le : ∀ t ∈ Ioi (0 : ℝ), |rem t| ≤ (3 / 2) * Real.exp (-(M * t)) := fun t ht => by
    have ht_pos : 0 < t := ht
    dsimp only [rem]
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    have htri : |t * Real.sin M + Real.cos M| ≤ t + 1 := by
      calc
        |t * Real.sin M + Real.cos M| ≤ |t * Real.sin M| + |Real.cos M| := abs_add_le _ _
        _ = t * |Real.sin M| + |Real.cos M| := by rw [abs_mul, abs_of_pos ht_pos]
        _ ≤ t * 1 + 1 := add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one M) ht_pos.le) (Real.abs_cos_le_one M)
        _ = t + 1 := by ring
    have hfrac : (t + 1) / (1 + t ^ 2) ≤ 3 / 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 1 + t ^ 2)]
      nlinarith [sq_nonneg (t - 1 / 3)]
    have hexp_eq : -t * M = -(M * t) := by ring
    rw [hexp_eq, mul_div_assoc]
    calc
      Real.exp (-(M * t)) * (|t * Real.sin M + Real.cos M| / (1 + t ^ 2))
          ≤ Real.exp (-(M * t)) * ((t + 1) / (1 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right htri (by positivity)) (Real.exp_pos _).le
      _ ≤ Real.exp (-(M * t)) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hfrac (Real.exp_pos _).le
      _ = (3 / 2) * Real.exp (-(M * t)) := mul_comm _ _
  have hrem_int : IntegrableOn rem (Ioi (0 : ℝ)) := by
    refine ((T001_199.integrableOn_exp_neg_mul_Ioi hM).const_mul (3 / 2)).mono' ?_ ?_
    · exact (by
        unfold rem
        exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t * M) * (t * Real.sin M + Real.cos M)).div
          (by fun_prop) fun t => (by positivity : 1 + t ^ 2 ≠ 0)) : Continuous rem).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs]
      exact hrem_le t ht
  have hpi2 : (∫ t in Ioi (0 : ℝ), (1 + t ^ 2)⁻¹) = Real.pi / 2 := by
    rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
  have hdiff_eq : (∫ u in (0 : ℝ)..M, Real.sinc u) - Real.pi / 2 =
      -∫ t in Ioi (0 : ℝ), rem t := by
    rw [← hlhs, hswap]
    simp_rw [hrhs_inner]
    rw [integral_sub integrable_inv_one_add_sq.integrableOn hrem_int, hpi2]
    ring
  rw [hdiff_eq, abs_neg]
  calc
    |∫ t in Ioi (0 : ℝ), rem t|
        ≤ ∫ t in Ioi (0 : ℝ), |rem t| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := rem) (μ := volume.restrict (Ioi (0 : ℝ)))
    _ ≤ ∫ t in Ioi (0 : ℝ), (3 / 2) * Real.exp (-(M * t)) :=
      setIntegral_mono_on hrem_int.abs ((T001_199.integrableOn_exp_neg_mul_Ioi hM).const_mul (3 / 2))
        measurableSet_Ioi hrem_le
    _ = (3 / 2) * M⁻¹ := by
      rw [integral_const_mul, T001_199.integral_exp_neg_mul_Ioi hM]
    _ = 3 / (2 * M) := by field_simp [hM.ne']

/-- Dirichlet sine integral limit: `∫ u in 0..M, Real.sinc u → π / 2` as `M → +∞`. -/
theorem tendsto_integral_sinc_atTop :
    Tendsto (fun M : ℝ => ∫ u in (0 : ℝ)..M, Real.sinc u) atTop (𝓝 (Real.pi / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (3 / (2 * ε) + 1), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : 3 / (2 * ε) + 1 ≤ M := le_trans (le_max_right _ _) hM
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM1
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_integral_sinc_sub_pi_div_two_le hM_pos) ?_
  rw [div_lt_iff₀ (by positivity : 0 < 2 * M)]
  have h3 : 3 / (2 * ε) < M := by linarith
  have h4 := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp h3
  linarith

/-- Symmetric improper Dirichlet integral of `sincKernel R`:
for every `R > 0`, `∫ p in (-M)..M, sincKernel R p → 1` as `M → +∞`. -/
theorem tendsto_integral_sincKernel_atTop {R : ℝ} (hR : 0 < R) :
    Tendsto (fun M : ℝ => ∫ p in (-M)..M, sincKernel R p) atTop (𝓝 1) := by
  have heq : ∀ M : ℝ, (∫ p in (-M)..M, sincKernel R p) =
      (2 / Real.pi) * ∫ u in (0 : ℝ)..(M * R), Real.sinc u := fun M => by
    have hcont := continuous_sincKernel R
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-M) 0) (hcont.intervalIntegrable 0 M)]
    have hneg : (∫ p in (-M)..(0 : ℝ), sincKernel R p) = ∫ p in (0 : ℝ)..M, sincKernel R p := by
      have hc := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := M) (f := sincKernel R)
      simp only [neg_zero, sincKernel_neg_right] at hc
      exact hc.symm
    rw [hneg]
    unfold sincKernel
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_right
      (f := Real.sinc) (a := (0 : ℝ)) (b := M) hR.ne'
    rw [zero_mul, smul_eq_mul] at hcomp
    have hmul : R * ∫ p in (0 : ℝ)..M, Real.sinc (p * R) = ∫ u in (0 : ℝ)..(M * R), Real.sinc u := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc
      R / Real.pi * (∫ p in (0 : ℝ)..M, Real.sinc (p * R)) +
          R / Real.pi * (∫ p in (0 : ℝ)..M, Real.sinc (p * R))
          = (2 / Real.pi) * (R * ∫ p in (0 : ℝ)..M, Real.sinc (p * R)) := by ring
      _ = (2 / Real.pi) * ∫ u in (0 : ℝ)..(M * R), Real.sinc u := by rw [hmul]
  have hMR : Tendsto (fun M : ℝ => M * R) atTop atTop :=
    Tendsto.atTop_mul_const hR tendsto_id
  have hlim := (tendsto_integral_sinc_atTop.comp hMR).const_mul (2 / Real.pi)
  have hval : (2 / Real.pi) * (Real.pi / 2) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  rw [hval] at hlim
  exact hlim.congr fun M => (heq M).symm

/-- **Equivalent 1D Fourier integral for `sharpSusceptibility`** (`mK > 0, R > 0`):
the symmetric improper momentum integral
`χ₀ * ∫ p in (-M)..M, (p² / (p² + mK²)) * sincKernel R p` converges as `M → +∞` to
`sharpSusceptibility χ₀ R mK = χ₀ * exp(-mK * R)`. -/
theorem tendsto_sharpSusceptibility_fourier_improper (χ₀ : ℝ) {mK R : ℝ}
    (hmK : 0 < mK) (hR : 0 < R) :
    Tendsto
      (fun M : ℝ => χ₀ * ∫ p in (-M)..M, (p ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p)
      atTop (𝓝 (sharpSusceptibility χ₀ R mK)) := by
  have hrem_lim :
      Tendsto (fun M : ℝ => ∫ p in (-M)..M, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p)
        atTop (𝓝 (∫ p : ℝ, (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p)) := by
    have hint := integrable_massive_sinc hmK R
    have h1 := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    simpa only [id_eq] using h1
  have hsub := ((tendsto_integral_sincKernel_atTop hR).sub hrem_lim).const_mul χ₀
  rw [← sharpSusceptibility_eq_fourier_decomposed χ₀ R hmK] at hsub
  refine hsub.congr fun M => ?_
  congr 1
  have hc1 : IntervalIntegrable (sincKernel R) volume (-M) M :=
    (continuous_sincKernel R).intervalIntegrable (-M) M
  have hc2 : IntervalIntegrable
      (fun p : ℝ => (mK ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel R p) volume (-M) M :=
    ((continuous_const.div (by fun_prop) fun p => (by positivity : p ^ 2 + mK ^ 2 ≠ 0)).mul
      (continuous_sincKernel R)).intervalIntegrable (-M) M
  rw [← intervalIntegral.integral_sub hc1 hc2]
  refine intervalIntegral.integral_congr fun p _ => ?_
  have hden : p ^ 2 + mK ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Boundary jump at `R = 0`: since `sincKernel 0 p = 0` (`sincKernel_zero_radius`), the
symmetric improper Fourier integral tends to `0` as `M → +∞` for all `χ₀, mK : ℝ`
(whereas `sharpSusceptibility χ₀ 0 mK = χ₀` by `sharpSusceptibility_zero_radius`, and
`lim_{R → 0⁺} sharpSusceptibility χ₀ R mK = χ₀` for `mK > 0` by
`tendsto_sharpSusceptibility_small_R`). -/
theorem tendsto_fourier_improper_zero_radius (χ₀ mK : ℝ) :
    Tendsto
      (fun M : ℝ => χ₀ * ∫ p in (-M)..M, (p ^ 2 / (p ^ 2 + mK ^ 2)) * sincKernel 0 p)
      atTop (𝓝 0) := by
  simp [sincKernel_zero_radius]

/-! ## Section 3: Direct comparison against T001-199's 4D Gaussian window -/

/-- **Exact convex lower bound for `T001_199.susceptibilityShape`:**
for every `z > 0`, `(1 + z)⁻¹ < T001_199.susceptibilityShape z`.
Proved without `E₁` or case splits by integrating the algebraic tangent-line identity
`t² / (t + z) - (1 + z)⁻¹ - (1 + 2z) / (1 + z)² * (t - 1) = z² (t - 1)² / ((t + z)(1 + z)²) ≥ 0`
against `exp(-t)` on `(0, +∞)`. -/
theorem susceptibilityShape_gt_inv_one_add {z : ℝ} (hz : 0 < z) :
    (1 + z)⁻¹ < T001_199.susceptibilityShape z := by
  have hz1 : 0 < 1 + z := by linarith
  let rem : ℝ → ℝ := fun t => z ^ 2 * (t - 1) ^ 2 / ((t + z) * (1 + z) ^ 2) * Real.exp (-t)
  have hdiff : T001_199.susceptibilityShape z - (1 + z)⁻¹ = ∫ t in Ioi (0 : ℝ), rem t := by
    have htan : (1 + z)⁻¹ =
        ∫ t in Ioi (0 : ℝ),
          ((1 + z)⁻¹ * Real.exp (-t) +
            ((1 + 2 * z) / (1 + z) ^ 2) * (t * Real.exp (-t) - Real.exp (-t))) := by
      have h1 : IntegrableOn (fun t : ℝ => (1 + z)⁻¹ * Real.exp (-t)) (Ioi (0 : ℝ)) :=
        T001_199.integrableOn_Ioi_exp_neg.const_mul _
      have h2 : IntegrableOn
          (fun t : ℝ => ((1 + 2 * z) / (1 + z) ^ 2) * (t * Real.exp (-t) - Real.exp (-t)))
          (Ioi (0 : ℝ)) :=
        (T001_199.integrableOn_Ioi_mul_exp_neg.sub T001_199.integrableOn_Ioi_exp_neg).const_mul _
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
        integral_sub T001_199.integrableOn_Ioi_mul_exp_neg T001_199.integrableOn_Ioi_exp_neg,
        T001_199.integral_Ioi_exp_neg, T001_199.integral_Ioi_mul_exp_neg]
      ring
    have htan_int : IntegrableOn
        (fun t : ℝ => (1 + z)⁻¹ * Real.exp (-t) +
          ((1 + 2 * z) / (1 + z) ^ 2) * (t * Real.exp (-t) - Real.exp (-t))) (Ioi (0 : ℝ)) :=
      (T001_199.integrableOn_Ioi_exp_neg.const_mul _).add
        ((T001_199.integrableOn_Ioi_mul_exp_neg.sub T001_199.integrableOn_Ioi_exp_neg).const_mul _)
    rw [htan]
    unfold T001_199.susceptibilityShape
    rw [← integral_sub (T001_199.integrableOn_susceptibilityShape_integrand hz) htan_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have htz : 0 < t + z := by linarith [mem_Ioi.mp ht]
    dsimp only [rem]
    field_simp [htz.ne', hz1.ne']
    ring
  have hrem_int : IntegrableOn rem (Ioi (0 : ℝ)) := by
    have htan_int : IntegrableOn
        (fun t : ℝ => (1 + z)⁻¹ * Real.exp (-t) +
          ((1 + 2 * z) / (1 + z) ^ 2) * (t * Real.exp (-t) - Real.exp (-t))) (Ioi (0 : ℝ)) :=
      (T001_199.integrableOn_Ioi_exp_neg.const_mul _).add
        ((T001_199.integrableOn_Ioi_mul_exp_neg.sub T001_199.integrableOn_Ioi_exp_neg).const_mul _)
    refine ((T001_199.integrableOn_susceptibilityShape_integrand hz).sub htan_int).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    have htz : 0 < t + z := by linarith [mem_Ioi.mp ht]
    dsimp only [Pi.sub_apply, rem]
    field_simp [htz.ne', hz1.ne']
    ring
  have hpos : 0 < ∫ t in Ioi (0 : ℝ), rem t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hrem_int).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      dsimp only [rem]
      exact mul_nonneg (div_nonneg (by positivity) (by positivity)) (Real.exp_pos _).le
    · have hsub : Ioi (1 : ℝ) ⊆ Function.support rem ∩ Ioi (0 : ℝ) := by
        intro t ht
        have ht1 : 1 < t := ht
        refine ⟨?_, Set.mem_Ioi.mpr (by linarith)⟩
        dsimp only [rem]
        have hne : t - 1 ≠ 0 := by linarith
        exact (mul_pos (div_pos (mul_pos (sq_pos_of_pos hz) (sq_pos_of_ne_zero hne))
          (mul_pos (by linarith) (sq_pos_of_pos hz1))) (Real.exp_pos _)).ne'
      have hvol : (volume : Measure ℝ) (Ioi (1 : ℝ)) = ⊤ := Real.volume_Ioi
      exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)
  linarith

/-- **Global strict dominance (no crossing on `(0, +∞)`):**
for every `u > 0`,
`sharpShape u = exp(-u) < (1 + u² / 4)⁻¹ < T001_199.susceptibilityShape (u² / 4)`. -/
theorem sharpShape_lt_gaussianShape {u : ℝ} (hu : 0 < u) :
    sharpShape u < (1 + u ^ 2 / 4)⁻¹ ∧
    (1 + u ^ 2 / 4)⁻¹ < T001_199.susceptibilityShape (u ^ 2 / 4) := by
  have hz : 0 < u ^ 2 / 4 := by positivity
  have hexp_bound : 1 + u ^ 2 / 4 < Real.exp u := by
    have h1 : 1 + u / 2 ≤ Real.exp (u / 2) := by
      have h := Real.add_one_le_exp (u / 2)
      linarith
    have hsq : (1 + u / 2) ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have heq : Real.exp (u / 2) ^ 2 = Real.exp u := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq] at hsq
    nlinarith
  have hfirst : sharpShape u < (1 + u ^ 2 / 4)⁻¹ := by
    unfold sharpShape
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by positivity : 0 < 1 + u ^ 2 / 4) hexp_bound
  exact ⟨hfirst, susceptibilityShape_gt_inv_one_add hz⟩

/-- Direct susceptibility comparison for all `R > 0, mK > 0` (`χ₀ > 0`):
the 1D sharp-window susceptibility is strictly smaller than `T001_199`'s 4D Gaussian-window
susceptibility everywhere on `(0, +∞)` (no crossing). -/
theorem sharpSusceptibility_lt_gaussianSusceptibility {χ₀ R mK : ℝ}
    (hχ : 0 < χ₀) (hR : 0 < R) (hmK : 0 < mK) :
    sharpSusceptibility χ₀ R mK < T001_199.gaussianSusceptibility χ₀ R mK := by
  rw [sharpSusceptibility_eq_shape χ₀ mK hR.le,
    T001_199.gaussianSusceptibility_eq_shape χ₀ hR hmK]
  have hsq : (mK * R) ^ 2 / 4 = R ^ 2 * mK ^ 2 / 4 := by ring
  have hlt := sharpShape_lt_gaussianShape (mul_pos hmK hR)
  rw [hsq] at hlt
  exact mul_lt_mul_of_pos_left (lt_trans hlt.1 hlt.2) hχ

/-- Small-radius ratio limit: `sharpShape u / susceptibilityShape (u² / 4) → 1` as `u → 0⁺`. -/
theorem tendsto_sharpShape_div_gaussianShape_zero_right :
    Tendsto (fun u : ℝ => sharpShape u / T001_199.susceptibilityShape (u ^ 2 / 4))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hz : Tendsto (fun u : ℝ => u ^ 2 / 4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun u : ℝ => u ^ 2 / 4) := by fun_prop
      simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mem_Ioi.mpr (by have hu' : 0 < u := hu; positivity)
  have hden := T001_199.tendsto_susceptibilityShape_zero_right.comp hz
  have hdiv := tendsto_sharpShape_zero_right.div hden one_ne_zero
  rw [div_one] at hdiv
  exact hdiv.congr fun _ => rfl

/-- **Super-polynomial exponential vs algebraic decay contrast:**
for **every** natural power `p : ℕ`,
`u ^ p * (sharpShape u / T001_199.susceptibilityShape (u² / 4)) → 0` as `u → +∞`
(since `sharpShape u = exp(-u)` decays exponentially while `susceptibilityShape (u² / 4) ~ 8 / u²`). -/
theorem tendsto_pow_mul_sharpShape_div_gaussianShape_atTop (p : ℕ) :
    Tendsto (fun u : ℝ => u ^ p * (sharpShape u / T001_199.susceptibilityShape (u ^ 2 / 4)))
      atTop (𝓝 0) := by
  have hnum : Tendsto (fun u : ℝ => u ^ (p + 2) * sharpShape u) atTop (𝓝 0) :=
    T001_199.tendsto_pow_mul_exp_neg_atTop (p + 2)
  have hz : Tendsto (fun u : ℝ => u ^ 2 / 4) atTop atTop := by
    have hsq : Tendsto (fun u : ℝ => u ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    simpa [div_eq_mul_inv] using Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < 4⁻¹) hsq
  have hden : Tendsto (fun u : ℝ => u ^ 2 * T001_199.susceptibilityShape (u ^ 2 / 4)) atTop (𝓝 8) := by
    have h1 := (T001_199.tendsto_mul_susceptibilityShape_atTop.comp hz).const_mul (4 : ℝ)
    have hval : (4 : ℝ) * 2 = 8 := by norm_num
    rw [hval] at h1
    refine h1.congr fun u => by simp only [Function.comp_apply]; ring
  have hdiv := hnum.div hden (by norm_num : (8 : ℝ) ≠ 0)
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
  have hu_ne : u ≠ 0 := (mem_Ioi.mp hu).ne'
  have hs_ne : T001_199.susceptibilityShape (u ^ 2 / 4) ≠ 0 :=
    (T001_199.susceptibilityShape_bounds (by have hu' : 0 < u := hu; positivity)).1.ne'
  dsimp only [Pi.div_apply]
  rw [pow_add]
  field_simp [hu_ne, hs_ne]

/-- Large-argument ratio limit: `sharpShape u / susceptibilityShape (u² / 4) → 0` as `u → +∞`. -/
theorem tendsto_sharpShape_div_gaussianShape_atTop :
    Tendsto (fun u : ℝ => sharpShape u / T001_199.susceptibilityShape (u ^ 2 / 4))
      atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_sharpShape_div_gaussianShape_atTop 0

/-- Large-radius ratio limit for fixed `mK > 0` and `χ₀ ≠ 0`:
`sharpSusceptibility χ₀ R mK / T001_199.gaussianSusceptibility χ₀ R mK → 0` as `R → +∞`. -/
theorem tendsto_sharpSusceptibility_div_gaussianSusceptibility_atTop {χ₀ mK : ℝ}
    (hχ : χ₀ ≠ 0) (hmK : 0 < mK) :
    Tendsto (fun R : ℝ => sharpSusceptibility χ₀ R mK / T001_199.gaussianSusceptibility χ₀ R mK)
      atTop (𝓝 0) := by
  have hu : Tendsto (fun R : ℝ => mK * R) atTop atTop :=
    Tendsto.const_mul_atTop hmK tendsto_id
  have hcomp := tendsto_sharpShape_div_gaussianShape_atTop.comp hu
  refine hcomp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  have hR' : 0 < R := hR
  rw [Function.comp_apply, sharpSusceptibility_eq_shape χ₀ mK hR'.le,
    T001_199.gaussianSusceptibility_eq_shape χ₀ hR' hmK]
  have hsq : (mK * R) ^ 2 / 4 = R ^ 2 * mK ^ 2 / 4 := by ring
  rw [hsq, mul_div_mul_left _ _ hχ]

/-- **Direct head-to-head comparison of the `R² m_K²`-rescaled large-radius tails:**
for every `χ₀ : ℝ` and every `mK > 0`, as `R → +∞`,
1. `R² * mK² * sharpSusceptibility χ₀ R mK → 0` (exponential decay `exp(-mK * R)` beats `R² mK²`);
2. `R² * mK² * T001_199.gaussianSusceptibility χ₀ R mK → 8 * χ₀` (exact algebraic `2 / z = 8 / (R² mK²)` tail). -/
theorem tendsto_sharp_vs_gaussian_tail_atTop (χ₀ : ℝ) {mK : ℝ} (hmK : 0 < mK) :
    Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 * sharpSusceptibility χ₀ R mK) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 * T001_199.gaussianSusceptibility χ₀ R mK)
      atTop (𝓝 (8 * χ₀)) := by
  constructor
  · have hu : Tendsto (fun R : ℝ => mK * R) atTop atTop :=
      Tendsto.const_mul_atTop hmK tendsto_id
    have h1 := ((T001_199.tendsto_pow_mul_exp_neg_atTop 2).comp hu).const_mul χ₀
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with R hR
    rw [Function.comp_apply, sharpSusceptibility_eq_exp χ₀ mK hR]
    have hneg : -(mK * R) = -mK * R := by ring
    rw [hneg]; ring
  · have hz : Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 / 4) atTop atTop := by
      have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
      have hmul : Tendsto (fun R : ℝ => (mK ^ 2 / 4) * R ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by positivity) hsq
      exact hmul.congr fun R => by ring
    have h1 := (T001_199.tendsto_mul_susceptibilityShape_atTop.comp hz).const_mul (4 * χ₀)
    have hval : 4 * χ₀ * 2 = 8 * χ₀ := by ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    rw [Function.comp_apply, T001_199.gaussianSusceptibility_eq_shape χ₀ hR hmK]
    ring

/-! ## Section 4: Source-linked `ProvenanceRecord`s (`Ai:2024cnp`) -/

/-- Provenance record for `Ai:2024cnp#EQ-98` (`cpconservation.tex` L1106–1109). -/
def eq98_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-98"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_204.tendsto_sharpSusceptibility_fourier_improper"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1106
    lineEnd := 1109
    latexLabel := none
  }
  assumptions := []
  validityLimits := ["Ai:2024cnp#LIMIT-48"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#EQ-99` (`eq:KKcorrelatormassive`, L1114–1118). -/
def eq99_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-99"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_204.sharpSusceptibility_eq_fourier_decomposed"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1114
    lineEnd := 1118
    latexLabel := some "eq:KKcorrelatormassive"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-78"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#CLAIM-132` (`cpconservation.tex` L1110). -/
def claim132_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-132"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_204.sincKernel_eq_fourier_window"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1110
    lineEnd := 1110
    latexLabel := none
  }
  assumptions := []
  validityLimits := ["Ai:2024cnp#LIMIT-48"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#CLAIM-133` (`cpconservation.tex` L1114). -/
def claim133_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-133"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_204.sharpSusceptibility_eq_exp"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1114
    lineEnd := 1114
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-77"]
  validityLimits := ["Ai:2024cnp#LIMIT-48"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#CLAIM-134` (`cpconservation.tex` L1119). -/
def claim134_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-134"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_204.tendsto_sharpSusceptibility_large_R"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1119
    lineEnd := 1119
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-78"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#CLAIM-135` (`cpconservation.tex` L1127–1135). -/
def claim135_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-135"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_204.tendsto_sharp_vs_gaussian_tail_atTop"
  kind := .claim
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1127
    lineEnd := 1135
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-77", "Ai:2024cnp#ASSUMP-78", "Ai:2024cnp#ASSUMP-79"]
  validityLimits := ["Ai:2024cnp#LIMIT-49", "Ai:2024cnp#LIMIT-50"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_204
