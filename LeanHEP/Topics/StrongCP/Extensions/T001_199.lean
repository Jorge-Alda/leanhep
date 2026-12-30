/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T001-199: 4D Gaussian-windowed massive-correlator susceptibility integral and limits

Tests the massive-correlator subvolume susceptibility calculation of `Ai:2024cnp`
(`arXiv:2404.16026v2`, `cpconservation.tex` L1106–1135, `#EQ-98`..`#EQ-101`,
`#CLAIM-132`..`#CLAIM-135`, `#ASSUMP-78`..`#ASSUMP-79`, `#LIMIT-48`..`#LIMIT-50`) directly
on Euclidean `ℝ⁴` (`Vec4 := Fin 4 → ℝ` with product Lebesgue measure), keeping continuum
4D QCD renormalization separate:

1. **Non-integrability of the printed inverted-exponent window (`#EQ-100`, `#ASSUMP-79`):**
   For every `R > 0`, the printed window `exp(-R² / r²)` (`invertedWindow R x`, extended by `0`
   at `x = 0`) at `cpconservation.tex` L1121–1123 satisfies `exp(-1) ≤ invertedWindow R x < 1`
   for all `R² ≤ sqNorm4 x` (failing to decay to `0` at large `r`). Proves
   `¬ Integrable (invertedWindow R) volume` and
   `¬ Integrable (fun x => (invertedWindow R x : ℂ) * cexp (-I * dot4 p (x - y))) volume`
   for every `R > 0` and every `p, y : Vec4`.
2. **Exact 4D Fourier transform of the centered and shifted Gaussian windows (`#EQ-98`, `#EQ-100`):**
   For `gaussianWindow R x := exp(-sqNorm4 x / R²)` (`R > 0`), proves the exact 4D Fourier
   transform `∫ x : Vec4, (gaussianWindow R x : ℂ) * cexp (-I * dot4 p x) = (π² R⁴ exp(-R² ‖p‖² / 4) : ℂ)`
   (`gaussianWindow_fourier_4d`) and exact `y`-invariance when shifting the window to `x - y`
   (`gaussianWindow_shifted_fourier_4d`).
3. **Exact Gaussian-windowed massive-correlator susceptibility (`#EQ-98`, `#EQ-99`, `#EQ-101`):**
   Defining `expIntE1 z := ∫ t in Ioi z, exp(-t) / t` and the printed exponential integral
   `expIntEi s := -∫ t in Ioi (-s), exp(-t) / t` (L1133, so `expIntEi (-z) = -expIntE1 z < 0`
   for `z > 0`), proves via Schwinger parameterization and 4D Fubini/Tonelli that for all
   `R > 0`, `mK > 0`, and `χ₀ : ℝ` (with `z := R² mK² / 4`):
   - `gaussianSusceptibility χ₀ R mK = χ₀ * (1 - z + z² * exp z * expIntE1 z)`
   - `= χ₀ * (1 - z - z² * exp z * expIntEi (-z))`
   - `= χ₀ * susceptibilityShape z`, where `susceptibilityShape z := ∫ u in Ioi 0, u² / (u + z) * exp (-u)`.
   In particular, **both the sign and prefactor in `#EQ-101` (L1127) are exact** under the
   standard convention `Ei(-z) = -E₁(z)` once the L1121–1123 inverted-exponent typo
   (`exp(-R²/r²) → exp(-r²/R²)`) and the L1127 symbol typo (`m⁴ → m_K⁴`) are corrected
   (`printedEQ101_eq_gaussianSusceptibility`). By contrast, if `mK > 0`, `χ₀ ≠ 0`, and
   `m⁴ ≠ m_K⁴` in the literal printed prefactor `R⁴ m⁴ / 16`, then
   `|printedEQ101 χ₀ R mK m - gaussianSusceptibility χ₀ R mK| → +∞`
   as `R → +∞` (`printedEQ101_mismatched_mass_diverges`); likewise flipping the sign to
   `1 - z + z² exp(z) Ei(-z) = 1 - z - z² exp(z) E₁(z)` yields divergence to `-∞` as `z → +∞`
   (`tendsto_wrongSignShape_atTop`). When `mK = 0` (`R > 0`), `gaussianSusceptibility χ₀ R 0 = χ₀`.
4. **Bounds, monotonicity, small/large-radius limits, limit-order noncommutativity, and `y = 0`
   sensitivity (`#CLAIM-132`..`#CLAIM-135`, `#LIMIT-48`..`#LIMIT-50`):**
   - For all `z > 0`: `0 < susceptibilityShape z < 1`, `1 - z < susceptibilityShape z < 1`,
     `2 / z - 6 / z² < susceptibilityShape z < 2 / z`, and `StrictAntiOn susceptibilityShape (Ioi 0)`.
   - Exact limits: `susceptibilityShape z → 1` as `z → 0⁺`, `susceptibilityShape z → 0` and
     `z * susceptibilityShape z → 2` as `z → +∞`; for fixed `mK > 0`,
     `gaussianSusceptibility χ₀ R mK → χ₀` as `R → 0⁺` (`R ≪ 1 / m_K`) and `→ 0` as
     `R → +∞` (`R ≫ 1 / m_K`).
   - Non-commuting limit order (for `χ₀ ≠ 0`): for every fixed `R > 0`,
     `gaussianSusceptibility χ₀ R mK → χ₀` as `mK → 0⁺`, whereas for every fixed `mK > 0`,
     `gaussianSusceptibility χ₀ R mK → 0` as `R → +∞`.
   - For an unshifted window centered at `0` and any `y : Vec4` (`#LIMIT-49`), proves
     `unshiftedGaussianSusceptibility χ₀ R 0 y = (χ₀ * exp(-sqNorm4 y / R²) : ℂ)` for `R > 0`
     and `‖unshiftedGaussianSusceptibility χ₀ R mK y‖ ≤ |χ₀| * susceptibilityShape (R² mK² / 4)`
     for `R > 0` and `mK > 0`.

- **Inspire Key:** `Ai:2024cnp` (`arXiv:2404.16026v2`)
- **LaTeX Source:** `cpconservation.tex:L1106-L1135` (`#EQ-98`..`#EQ-101`, `#CLAIM-132`..`#CLAIM-135`)
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.StrongCP.Extensions.T001_199

noncomputable section

open Real Filter Topology Set Finset MeasureTheory
open scoped Real BigOperators ENNReal

/-! ## Section 1: 4D Euclidean notation, inverted window non-integrability, and Gaussian Fourier transform -/

/-- Four-dimensional Euclidean coordinate or momentum vector (`Fin 4 → ℝ`). -/
abbrev Vec4 := Fin 4 → ℝ

/-- Squared Euclidean norm `∑ i : Fin 4, (x i) ^ 2` on `Vec4`. -/
def sqNorm4 (x : Vec4) : ℝ := ∑ i : Fin 4, (x i) ^ 2

/-- Euclidean inner product `∑ i : Fin 4, p i * x i` on `Vec4`. -/
def dot4 (p x : Vec4) : ℝ := ∑ i : Fin 4, p i * x i

theorem sqNorm4_nonneg (x : Vec4) : 0 ≤ sqNorm4 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqNorm4_eq_zero_iff (x : Vec4) : sqNorm4 x = 0 ↔ x = 0 := by
  unfold sqNorm4
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))]
  constructor
  · intro h
    ext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro hx i _
    simp [hx]

theorem continuous_sqNorm4 : Continuous sqNorm4 := by
  unfold sqNorm4
  fun_prop

theorem continuous_dot4 (p : Vec4) : Continuous (dot4 p) := by
  unfold dot4
  fun_prop

/-- Printed inverted-exponent window `exp(-R² / r²)` from `cpconservation.tex` L1121–1123
(`#EQ-100`, `#ASSUMP-79`), extended by `0` at `x = 0`. -/
def invertedWindow (R : ℝ) (x : Vec4) : ℝ :=
  if sqNorm4 x = 0 then 0 else Real.exp (-(R ^ 2) / sqNorm4 x)

theorem invertedWindow_nonneg (R : ℝ) (x : Vec4) : 0 ≤ invertedWindow R x := by
  unfold invertedWindow
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem invertedWindow_lt_one {R : ℝ} (hR : R ≠ 0) (x : Vec4) : invertedWindow R x < 1 := by
  unfold invertedWindow
  split_ifs with h0
  · exact zero_lt_one
  · have hpos : 0 < sqNorm4 x := lt_of_le_of_ne (sqNorm4_nonneg x) (Ne.symm h0)
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hR)) hpos

/-- For `R > 0`, wherever `R² ≤ sqNorm4 x` (i.e. `r ≥ R`), the printed inverted window
is bounded below by `exp(-1) > 0` instead of decaying to `0`. -/
theorem invertedWindow_ge_exp_neg_one {R : ℝ} (hR : 0 < R) {x : Vec4}
    (hx : R ^ 2 ≤ sqNorm4 x) :
    Real.exp (-1) ≤ invertedWindow R x := by
  have hpos : 0 < sqNorm4 x := lt_of_lt_of_le (sq_pos_of_pos hR) hx
  unfold invertedWindow
  rw [ite_eq_right_iff.mpr (fun h => absurd h hpos.ne')]
  apply Real.exp_le_exp.mpr
  rw [le_div_iff₀ hpos]
  linarith

/-- Non-integrability of the printed inverted-exponent window `exp(-R² / r²)` on `ℝ⁴`
for every `R > 0`: it stays `≥ exp(-1)` on `{x | ∀ i, R ≤ x i}`, which has infinite
4D Lebesgue measure. -/
theorem not_integrable_invertedWindow {R : ℝ} (hR : 0 < R) :
    ¬ Integrable (invertedWindow R) (volume : Measure Vec4) := by
  intro hint
  let s : Fin 4 → Set ℝ := fun _ => Ici R
  have hS_vol : (volume : Measure Vec4) (Set.univ.pi s) = ⊤ := by
    have hpi : (volume : Measure (Fin 4 → ℝ)) (Set.univ.pi s) = ∏ i : Fin 4, volume (s i) :=
      volume_pi_pi s
    have hprod : (∏ i : Fin 4, (volume : Measure ℝ) (s i)) = ⊤ := by
      simp only [s, Real.volume_Ici, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.top_pow (by decide)
    exact hpi.trans hprod
  have hle : ∀ x ∈ Set.univ.pi s, Real.exp (-1) ≤ invertedWindow R x := by
    intro x hx
    apply invertedWindow_ge_exp_neg_one hR
    have h0 : R ≤ x 0 := hx 0 (Set.mem_univ 0)
    have hsq0 : R ^ 2 ≤ (x 0) ^ 2 := by nlinarith
    have hsum : (x 0) ^ 2 ≤ sqNorm4 x :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ (0 : Fin 4))
    exact hsq0.trans hsum
  have hsub : Set.univ.pi s ⊆ {x : Vec4 | Real.exp (-1) ≤ invertedWindow R x} :=
    fun x hx => hle x hx
  have hfin : (volume : Measure Vec4) {x : Vec4 | Real.exp (-1) ≤ invertedWindow R x} < ⊤ :=
    hint.measure_ge_lt_top (Real.exp_pos (-1))
  have htop : (volume : Measure Vec4) {x : Vec4 | Real.exp (-1) ≤ invertedWindow R x} = ⊤ :=
    top_unique (by rw [← hS_vol]; exact measure_mono hsub)
  exact hfin.ne htop

/-- For every `R > 0` and every `p, y : Vec4`, the Fourier integrand with the printed
inverted window `exp(-R² / r²) * exp(-i p · (x - y))` is not Lebesgue integrable on `ℝ⁴`. -/
theorem not_integrable_invertedWindow_fourier {R : ℝ} (hR : 0 < R) (p y : Vec4) :
    ¬ Integrable
      (fun x : Vec4 =>
        (invertedWindow R x : ℂ) * Complex.exp (-Complex.I * (dot4 p (x - y) : ℂ)))
      (volume : Measure Vec4) := by
  intro hint
  have hnorm : Integrable (invertedWindow R) (volume : Measure Vec4) := by
    refine hint.norm.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (invertedWindow_nonneg R x)]
    have hphase : ‖Complex.exp (-Complex.I * (dot4 p (x - y) : ℂ))‖ = 1 := by
      have harg : -Complex.I * (dot4 p (x - y) : ℂ) = ((-dot4 p (x - y) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, mul_one]
  exact not_integrable_invertedWindow hR hnorm

/-- Corrected Gaussian spatial window `exp(-r² / R²)` on `ℝ⁴`. -/
def gaussianWindow (R : ℝ) (x : Vec4) : ℝ :=
  Real.exp (-(sqNorm4 x / R ^ 2))

/-- Exact 4D Fourier transform `π² R⁴ exp(-R² ‖p‖² / 4)` of `gaussianWindow R`
(for `R > 0`, where `‖p‖² := sqNorm4 p`). -/
def gaussianWindowHat (R : ℝ) (p : Vec4) : ℝ :=
  Real.pi ^ 2 * R ^ 4 * Real.exp (-(R ^ 2 * sqNorm4 p / 4))

theorem gaussianWindowHat_pos {R : ℝ} (hR : 0 < R) (p : Vec4) :
    0 < gaussianWindowHat R p := by
  unfold gaussianWindowHat
  positivity

/-- 1D Gaussian Fourier integral with negative phase sign `-i k x`. -/
theorem integral_gaussian_fourier_1d {R : ℝ} (hR : 0 < R) (k : ℝ) :
    (∫ x : ℝ, (Real.exp (-(x ^ 2 / R ^ 2)) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
      ((R * Real.sqrt Real.pi * Real.exp (-(R ^ 2 * k ^ 2 / 4)) : ℝ) : ℂ) := by
  have hb : 0 < (((1 / R ^ 2 : ℝ) : ℂ)).re := by
    rw [Complex.ofReal_re]
    positivity
  have hrew :
      (∫ x : ℝ, (Real.exp (-(x ^ 2 / R ^ 2)) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) =
        ∫ x : ℝ, Complex.exp (Complex.I * ((-k : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-((1 / R ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [mul_comm, Complex.ofReal_exp]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hrew, fourierIntegral_gaussian hb ((-k : ℝ) : ℂ)]
  have hpow : ((Real.pi : ℂ) / ((1 / R ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((R * Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hdiv : ((Real.pi : ℂ) / ((1 / R ^ 2 : ℝ) : ℂ)) = ((R ^ 2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      field_simp [hRne]
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ R ^ 2 * Real.pi),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have hexp :
      Complex.exp (-((-k : ℝ) : ℂ) ^ 2 / (4 * ((1 / R ^ 2 : ℝ) : ℂ))) =
        ((Real.exp (-(R ^ 2 * k ^ 2 / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    field_simp [hRne]
  rw [hpow, hexp, ← Complex.ofReal_mul]

/-- Exact 4D Fourier transform of the Gaussian window `exp(-r² / R²)` for `R > 0`. -/
theorem gaussianWindow_fourier_4d {R : ℝ} (hR : 0 < R) (p : Vec4) :
    (∫ x : Vec4, (gaussianWindow R x : ℂ) * Complex.exp (-Complex.I * (dot4 p x : ℂ))) =
      (gaussianWindowHat R p : ℂ) := by
  let f : Fin 4 → ℝ → ℂ := fun i u =>
    (Real.exp (-(u ^ 2 / R ^ 2)) : ℂ) * Complex.exp (-Complex.I * (p i : ℂ) * (u : ℂ))
  have hfac :
      (fun x : Vec4 => (gaussianWindow R x : ℂ) * Complex.exp (-Complex.I * (dot4 p x : ℂ))) =
        fun x : Vec4 => ∏ i : Fin 4, f i (x i) := by
    funext x
    dsimp only [f]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    have h1 :
        (∏ i : Fin 4, (Real.exp (-((x i) ^ 2 / R ^ 2)) : ℂ)) = (gaussianWindow R x : ℂ) := by
      rw [← Complex.ofReal_prod, ← Real.exp_sum]
      unfold gaussianWindow sqNorm4
      congr 2
      rw [Finset.sum_div, Finset.sum_neg_distrib]
    have h2 :
        (∑ i : Fin 4, -Complex.I * (p i : ℂ) * (x i : ℂ)) = -Complex.I * (dot4 p x : ℂ) := by
      unfold dot4
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2]
  rw [hfac, integral_fintype_prod_volume_eq_prod f]
  dsimp only [f]
  simp_rw [integral_gaussian_fourier_1d hR]
  rw [← Complex.ofReal_prod]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hpref : (R * Real.sqrt Real.pi) ^ 4 = Real.pi ^ 2 * R ^ 4 := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc
      (R * Real.sqrt Real.pi) ^ 4 = R ^ 4 * (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = R ^ 4 * Real.pi ^ 2 := by rw [hsq]
      _ = Real.pi ^ 2 * R ^ 4 := by ring
  have hsum : (∑ i : Fin 4, -(R ^ 2 * (p i) ^ 2 / 4)) = -(R ^ 2 * sqNorm4 p / 4) := by
    unfold sqNorm4
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]
  rw [hpref, hsum]
  rfl

/-- Translation invariance for `R > 0`: shifting the Gaussian window to `x - y` yields
`(gaussianWindowHat R p : ℂ)`, strictly independent of `y : Vec4`. -/
theorem gaussianWindow_shifted_fourier_4d {R : ℝ} (hR : 0 < R) (p y : Vec4) :
    (∫ x : Vec4,
        (gaussianWindow R (x - y) : ℂ) * Complex.exp (-Complex.I * (dot4 p (x - y) : ℂ))) =
      (gaussianWindowHat R p : ℂ) := by
  have htr := integral_sub_right_eq_self (μ := (volume : Measure Vec4))
    (fun x : Vec4 => (gaussianWindow R x : ℂ) * Complex.exp (-Complex.I * (dot4 p x : ℂ))) y
  exact htr.trans (gaussianWindow_fourier_4d hR p)

/-- Real 4D Gaussian integral `∫ p : Vec4, exp(-a * sqNorm4 p) = (π / a)²` for `a > 0`. -/
theorem integral_gaussian_4d {a : ℝ} (ha : 0 < a) :
    (∫ p : Vec4, Real.exp (-(a * sqNorm4 p))) = (Real.pi / a) ^ 2 := by
  let f : ℝ → ℝ := fun u => Real.exp (-(a * u ^ 2))
  have hfac : (fun p : Vec4 => Real.exp (-(a * sqNorm4 p))) =
      fun p : Vec4 => ∏ i : Fin 4, f (p i) := by
    funext p
    dsimp only [f]
    rw [← Real.exp_sum]
    unfold sqNorm4
    congr 1
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hfac, integral_fintype_prod_volume_eq_pow f]
  dsimp only [f]
  have h1d : (∫ x : ℝ, Real.exp (-(a * x ^ 2))) = Real.sqrt (Real.pi / a) := by
    have h := integral_gaussian a
    simpa only [neg_mul] using h
  rw [h1d, Fintype.card_fin]
  have hsq : Real.sqrt (Real.pi / a) ^ 2 = Real.pi / a :=
    Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)
  calc
    Real.sqrt (Real.pi / a) ^ 4 = (Real.sqrt (Real.pi / a) ^ 2) ^ 2 := by ring
    _ = (Real.pi / a) ^ 2 := by rw [hsq]

/-- Integrability of the 4D real Gaussian `p ↦ exp(-a * sqNorm4 p)` for `a > 0`. -/
theorem integrable_gaussian_4d {a : ℝ} (ha : 0 < a) :
    Integrable (fun p : Vec4 => Real.exp (-(a * sqNorm4 p))) (volume : Measure Vec4) := by
  let f : Fin 4 → ℝ → ℝ := fun _ u => Real.exp (-(a * u ^ 2))
  have hfac : (fun p : Vec4 => Real.exp (-(a * sqNorm4 p))) =
      fun p : Vec4 => ∏ i : Fin 4, f i (p i) := by
    funext p
    dsimp only [f]
    rw [← Real.exp_sum]
    unfold sqNorm4
    congr 1
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hfac]
  have h1d : Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2))) (volume : Measure ℝ) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq ha
  exact Integrable.fintype_prod (f := f) fun _ : Fin 4 => h1d

/-- Normalization of the 4D Gaussian window transform for `R > 0`:
`((2π)⁴)⁻¹ * ∫ p, gaussianWindowHat R p = 1`. -/
theorem integral_gaussianWindowHat {R : ℝ} (hR : 0 < R) :
    ((2 * Real.pi) ^ 4)⁻¹ * ∫ p : Vec4, gaussianWindowHat R p = 1 := by
  have hrew : (fun p : Vec4 => gaussianWindowHat R p) =
      fun p : Vec4 => (Real.pi ^ 2 * R ^ 4) * Real.exp (-((R ^ 2 / 4) * sqNorm4 p)) := by
    funext p
    unfold gaussianWindowHat
    congr 2
    ring
  rw [hrew, integral_const_mul, integral_gaussian_4d (by positivity : 0 < R ^ 2 / 4)]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hRne : R ≠ 0 := hR.ne'
  field_simp [hpi, hRne]
  ring

/-! ## Section 2: Elementary 1D exponential-integral machinery (`E₁` and printed `Ei`) -/

/-- Upper exponential integral `E₁(z) = ∫_z^∞ (e^{-t} / t) dt` (`z > 0`). -/
def expIntE1 (z : ℝ) : ℝ :=
  ∫ t in Ioi z, Real.exp (-t) / t

/-- Exponential integral `Ei(s) = -∫_{-s}^∞ (e^{-t} / t) dt`, matching `cpconservation.tex` L1133
verbatim. For `z > 0`, `expIntEi (-z) = -expIntE1 z < 0`. -/
def expIntEi (s : ℝ) : ℝ :=
  -∫ t in Ioi (-s), Real.exp (-t) / t

theorem expIntEi_neg (z : ℝ) : expIntEi (-z) = -expIntE1 z := by
  unfold expIntEi expIntE1
  rw [neg_neg]

/-- Right translation of an integral on `Ioi 0`: `∫ u in Ioi 0, g (u + z) = ∫ t in Ioi z, g t`. -/
theorem integral_comp_add_right_Ioi (g : ℝ → ℝ) (z : ℝ) :
    (∫ u in Ioi (0 : ℝ), g (u + z)) = ∫ t in Ioi z, g t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have htr := integral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi z).indicator g) z
  rw [← htr]
  congr 1
  funext u
  by_cases hu : u ∈ Ioi (0 : ℝ)
  · have huz : u + z ∈ Ioi z := by simp only [Set.mem_Ioi] at hu ⊢; linarith
    simp [Set.indicator_of_mem hu, Set.indicator_of_mem huz]
  · have huz : u + z ∉ Ioi z := by simp only [Set.mem_Ioi, not_lt] at hu ⊢; linarith
    simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem huz]

/-- Elementary decay `u ^ k * exp (-u) → 0` as `u → +∞` for every `k : ℕ`. -/
theorem tendsto_pow_mul_exp_neg_atTop (k : ℕ) :
    Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  exact h

/-- `∫ s in Ioi 0, exp (-a * s) = a⁻¹` for `a > 0`. -/
theorem integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-(a * s))) = a⁻¹ := by
  let g : ℝ → ℝ := fun s => -(a⁻¹ * Real.exp (-(a * s)))
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-(a * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).fun_neg
    have h2 : HasDerivAt g (-(a⁻¹ * (Real.exp (-(a * s)) * (-a)))) s :=
      ((h1.exp).const_mul a⁻¹).fun_neg
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => a * s) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.exp (-(a * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa [g] using (h2.const_mul a⁻¹).neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun s _ => (Real.exp_pos _).le) hlim
  simpa [g] using hint

theorem integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-(a * s))) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun s => -(a⁻¹ * Real.exp (-(a * s)))
  have hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g (Real.exp (-(a * s))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) s := by
      simpa using ((hasDerivAt_id s).const_mul a).fun_neg
    have h2 : HasDerivAt g (-(a⁻¹ * (Real.exp (-(a * s)) * (-a)))) s :=
      ((h1.exp).const_mul a⁻¹).fun_neg
    refine h2.congr_deriv ?_
    field_simp [ha.ne']
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => a * s) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun s : ℝ => Real.exp (-(a * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    simpa [g] using (h2.const_mul a⁻¹).neg
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun s _ => (Real.exp_pos _).le) hlim

theorem integral_Ioi_exp_neg : (∫ u in Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
  simpa using integral_exp_neg_mul_Ioi zero_lt_one

theorem integrableOn_Ioi_exp_neg : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) := by
  simpa using integrableOn_exp_neg_mul_Ioi zero_lt_one

theorem integral_Ioi_mul_exp_neg : (∫ u in Ioi (0 : ℝ), u * Real.exp (-u)) = 1 := by
  let g : ℝ → ℝ := fun u => -(u + 1) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) u := by
      simpa using ((hasDerivAt_id u).add_const 1).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_atTop 1).neg
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.neg
    have hsum : Tendsto (fun u : ℝ => -(u ^ 1 * Real.exp (-u)) + -Real.exp (-u)) atTop (𝓝 (0 + 0)) :=
      h1.add h2
    refine hsum.congr (fun u => ?_) |> fun h => by simpa using h
    dsimp only [g]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u hu => mul_nonneg (mem_Ioi.mp hu).le (Real.exp_pos _).le) hlim
  simpa [g] using hint

theorem integrableOn_Ioi_mul_exp_neg :
    IntegrableOn (fun u : ℝ => u * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun u => -(u + 1) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) u := by
      simpa using ((hasDerivAt_id u).add_const 1).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 := (tendsto_pow_mul_exp_neg_atTop 1).neg
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.neg
    have hsum : Tendsto (fun u : ℝ => -(u ^ 1 * Real.exp (-u)) + -Real.exp (-u)) atTop (𝓝 (0 + 0)) :=
      h1.add h2
    refine hsum.congr (fun u => ?_) |> fun h => by simpa using h
    dsimp only [g]
    ring
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u hu => mul_nonneg (mem_Ioi.mp hu).le (Real.exp_pos _).le) hlim

theorem integral_Ioi_sq_mul_exp_neg : (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.exp (-u)) = 2 := by
  let g : ℝ → ℝ := fun u => -(u ^ 2 + 2 * u + 2) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u ^ 2 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2)) (-(2 * u + 2)) u := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hb : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      exact ((ha.add hb).add_const 2).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h2 := (tendsto_pow_mul_exp_neg_atTop 2).neg
    have h1 := ((tendsto_pow_mul_exp_neg_atTop 1).const_mul 2).neg
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).neg
    have hsum := (h2.add h1).add h0
    refine hsum.congr (fun u => ?_) |> fun h => by simpa using h
    dsimp only [g]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hlim
  simpa [g] using hint

theorem integrableOn_Ioi_sq_mul_exp_neg :
    IntegrableOn (fun u : ℝ => u ^ 2 * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun u => -(u ^ 2 + 2 * u + 2) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u ^ 2 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2 + 2 * t + 2)) (-(2 * u + 2)) u := by
      have ha : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hb : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul 2
      exact ((ha.add hb).add_const 2).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    refine (h1.mul h2).congr_deriv ?_
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h2 := (tendsto_pow_mul_exp_neg_atTop 2).neg
    have h1 := ((tendsto_pow_mul_exp_neg_atTop 1).const_mul 2).neg
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2).neg
    have hsum := (h2.add h1).add h0
    refine hsum.congr (fun u => ?_) |> fun h => by simpa using h
    dsimp only [g]
    ring
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hlim

theorem integral_Ioi_cube_mul_exp_neg : (∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-u)) = 6 := by
  let g : ℝ → ℝ := fun u => -(u ^ 3 + 3 * u ^ 2 + 6 * u + 6) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u ^ 3 * Real.exp (-u)) u := by
    intro u _
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul 3
    have h1 : HasDerivAt (fun t : ℝ => 6 * t) 6 u := by
      simpa using (hasDerivAt_id u).const_mul 6
    have hp : HasDerivAt (fun t : ℝ => -(t ^ 3 + 3 * t ^ 2 + 6 * t + 6))
        (-(3 * u ^ 2 + 3 * (2 * u) + 6)) u := (((h3.add h2).add h1).add_const 6).neg
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    refine (hp.mul he).congr_deriv ?_
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h3 := (tendsto_pow_mul_exp_neg_atTop 3).neg
    have h2 := ((tendsto_pow_mul_exp_neg_atTop 2).const_mul 3).neg
    have h1 := ((tendsto_pow_mul_exp_neg_atTop 1).const_mul 6).neg
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 6).neg
    have hsum := ((h3.add h2).add h1).add h0
    refine hsum.congr (fun u => ?_) |> fun h => by simpa using h
    dsimp only [g]
    ring
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun u hu => mul_nonneg (pow_nonneg (mem_Ioi.mp hu).le 3) (Real.exp_pos _).le) hlim
  simpa [g] using hint

theorem integrableOn_Ioi_cube_mul_exp_neg :
    IntegrableOn (fun u : ℝ => u ^ 3 * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  let g : ℝ → ℝ := fun u => -(u ^ 3 + 3 * u ^ 2 + 6 * u + 6) * Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (u ^ 3 * Real.exp (-u)) u := by
    intro u _
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * u ^ 2) u := by
      simpa using hasDerivAt_pow 3 u
    have h2 : HasDerivAt (fun t : ℝ => 3 * t ^ 2) (3 * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul 3
    have h1 : HasDerivAt (fun t : ℝ => 6 * t) 6 u := by
      simpa using (hasDerivAt_id u).const_mul 6
    have hp : HasDerivAt (fun t : ℝ => -(t ^ 3 + 3 * t ^ 2 + 6 * t + 6))
        (-(3 * u ^ 2 + 3 * (2 * u) + 6)) u := (((h3.add h2).add h1).add_const 6).neg
    have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u :=
      (hasDerivAt_id u).neg.exp
    refine (hp.mul he).congr_deriv ?_
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h3 := (tendsto_pow_mul_exp_neg_atTop 3).neg
    have h2 := ((tendsto_pow_mul_exp_neg_atTop 2).const_mul 3).neg
    have h1 := ((tendsto_pow_mul_exp_neg_atTop 1).const_mul 6).neg
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 6).neg
    have hsum := ((h3.add h2).add h1).add h0
    refine hsum.congr (fun u => ?_) |> fun h => by simpa using h
    dsimp only [g]
    ring
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv
    (fun u hu => mul_nonneg (pow_nonneg (mem_Ioi.mp hu).le 3) (Real.exp_pos _).le) hlim

theorem integrableOn_exp_neg_Ioi_of_pos {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi z) :=
  integrableOn_Ioi_exp_neg.mono_set (Ioi_subset_Ioi hz.le)

theorem integrableOn_exp_neg_div_Ioi {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi z) := by
  refine ((integrableOn_exp_neg_Ioi_of_pos hz).const_mul z⁻¹).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun t ht => (hz.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hz.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le ht_pos.le),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hz ht.le) (Real.exp_pos _).le

theorem integrableOn_exp_neg_div_sq_Ioi {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t ^ 2) (Ioi z) := by
  refine ((integrableOn_exp_neg_Ioi_of_pos hz).const_mul (z ^ 2)⁻¹).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.div (continuousOn_id.pow 2)
      fun t ht => pow_ne_zero 2 (hz.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hz.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ (sq_pos_of_pos hz) (pow_le_pow_left₀ hz.le ht.le 2)) (Real.exp_pos _).le

/-- Exact integration-by-parts identity `∫_z^∞ e^{-t}/t² dt = e^{-z}/z - E₁(z)` for `z > 0`. -/
theorem integral_exp_neg_div_sq_Ioi {z : ℝ} (hz : 0 < z) :
    (∫ t in Ioi z, Real.exp (-t) / t ^ 2) = Real.exp (-z) / z - expIntE1 z := by
  let g : ℝ → ℝ := fun t => -(Real.exp (-t) / t)
  have hderiv : ∀ t ∈ Ici z, HasDerivAt g (Real.exp (-t) / t ^ 2 + Real.exp (-t) / t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hz ht
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_id t).neg.exp
    have hd := (he.div (hasDerivAt_id t) ht_pos.ne').fun_neg
    refine hd.congr_deriv ?_
    simp only [id_eq]
    field_simp [ht_pos.ne']
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h2 : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hmul := (h1.mul h2).neg
    refine hmul.congr (fun t => ?_) |> fun h => by simpa using h
    dsimp only [g]
    rw [div_eq_mul_inv]
  have hsum := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht => add_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (div_nonneg (Real.exp_pos _).le (hz.trans ht).le)) hlim
  rw [integral_add (integrableOn_exp_neg_div_sq_Ioi hz) (integrableOn_exp_neg_div_Ioi hz)] at hsum
  unfold expIntE1
  dsimp only [g] at hsum
  linarith

/-- For `z > 0`, `E₁(z) > 0`. -/
theorem expIntE1_pos {z : ℝ} (hz : 0 < z) : 0 < expIntE1 z := by
  unfold expIntE1
  have hcont : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Ioi z) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      fun t ht => (hz.trans ht).ne'
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_exp_neg_div_Ioi hz)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_nonneg (Real.exp_pos _).le (hz.trans ht).le
  · have hsub : Ioi z ⊆ Function.support (fun t : ℝ => Real.exp (-t) / t) ∩ Ioi z := by
      intro t ht
      refine ⟨?_, ht⟩
      exact (div_pos (Real.exp_pos _) (hz.trans ht)).ne'
    have hvol : (volume : Measure ℝ) (Ioi z) = ⊤ := Real.volume_Ioi
    exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)

/-- For `z > 0`, `Ei(-z) = -E₁(z) < 0`. -/
theorem expIntEi_neg_lt_zero {z : ℝ} (hz : 0 < z) : expIntEi (-z) < 0 := by
  rw [expIntEi_neg]
  exact neg_lt_zero.mpr (expIntE1_pos hz)

/-- Shifted exponential integral: `∫_0^∞ e^{-u} / (u + z) du = e^z E₁(z)`
(convergent for `z > 0`; for `z ≤ 0`, both non-integrable Bochner integrals default to `0`). -/
theorem integral_Ioi_exp_neg_div_add (z : ℝ) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-u) / (u + z)) = Real.exp z * expIntE1 z := by
  have hrew : (fun u : ℝ => Real.exp (-u) / (u + z)) =
      fun u : ℝ => Real.exp z * (Real.exp (-(u + z)) / (u + z)) := by
    funext u
    rw [← mul_div_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hrew, integral_const_mul, integral_comp_add_right_Ioi (fun t => Real.exp (-t) / t) z]
  rfl

theorem integrableOn_Ioi_exp_neg_div_add {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) / (u + z)) (Ioi (0 : ℝ)) := by
  refine (integrableOn_Ioi_exp_neg.const_mul z⁻¹).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp continuous_neg).continuousOn.div
      (continuousOn_id.add continuousOn_const)
      fun u hu => (by linarith [mem_Ioi.mp hu] : u + z ≠ 0)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith)),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hz (by linarith)) (Real.exp_pos _).le

/-! ## Section 3: Exact 4D Gaussian-windowed massive-correlator susceptibility (`#EQ-98`, `#EQ-99`, `#EQ-101`) -/

/-- Massive Euclidean kernel `p² / (p² + m_K²)` arising from contracting `p_μ p_ν` with the
massive current correlator `χ₀ δ_{μν} / (p² + m_K²)` (`#EQ-98`, `#EQ-99`). -/
def massiveKernel (mK : ℝ) (p : Vec4) : ℝ :=
  sqNorm4 p / (sqNorm4 p + mK ^ 2)

/-- Exact 4D Gaussian-windowed massive-correlator susceptibility integral:
`χ₀ * (2π)⁻⁴ * ∫_{ℝ⁴} gaussianWindowHat R p * (‖p‖² / (‖p‖² + m_K²)) dp`. -/
def gaussianSusceptibility (χ₀ R mK : ℝ) : ℝ :=
  χ₀ * ((2 * Real.pi) ^ 4)⁻¹ * ∫ p : Vec4, gaussianWindowHat R p * massiveKernel mK p

/-- Dimensionless radial susceptibility shape function `F(z) = ∫_0^∞ (u² / (u + z)) e^{-u} du`. -/
def susceptibilityShape (z : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ 2 / (u + z) * Real.exp (-u)

/-- Printed `#EQ-101` expression from `cpconservation.tex` L1127, retaining the distinct printed
mass symbol `m` in the prefactor `R⁴ m⁴ / 16` alongside `m_K` in `z = R² m_K² / 4`. -/
def printedEQ101 (χ₀ R mK m : ℝ) : ℝ :=
  χ₀ * (1 - (R ^ 4 * m ^ 4 / 16) * Real.exp (R ^ 2 * mK ^ 2 / 4) *
    expIntEi (-(R ^ 2 * mK ^ 2 / 4)) - R ^ 2 * mK ^ 2 / 4)

/-- Opposite-sign control function `1 - z + z² e^z Ei(-z) = 1 - z - z² e^z E₁(z)`. -/
def wrongSignShape (z : ℝ) : ℝ :=
  1 - z + z ^ 2 * Real.exp z * expIntEi (-z)

/-- In the massless limit `m_K = 0` (`R > 0`), `massiveKernel 0 p = 1` a.e. on `ℝ⁴`, so
`gaussianSusceptibility χ₀ R 0 = χ₀`. -/
theorem gaussianSusceptibility_massless (χ₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    gaussianSusceptibility χ₀ R 0 = χ₀ := by
  unfold gaussianSusceptibility
  have hae : (fun p : Vec4 => gaussianWindowHat R p * massiveKernel 0 p) =ᵐ[volume]
      fun p : Vec4 => gaussianWindowHat R p := by
    have h0 : (volume : Measure Vec4) ({0} : Set Vec4) = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr h0] with p hp
    have hsq_ne : sqNorm4 p ≠ 0 := by
      intro hsq
      exact hp ((sqNorm4_eq_zero_iff p).mp hsq)
    unfold massiveKernel
    simp [hsq_ne]
  rw [integral_congr_ae hae, mul_assoc, integral_gaussianWindowHat hR, mul_one]

/-- Integrability of `p ↦ gaussianWindowHat R p` on `Vec4` for `R > 0`. -/
theorem integrable_gaussianWindowHat {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : Vec4 => gaussianWindowHat R p) (volume : Measure Vec4) := by
  have hrew : (fun p : Vec4 => gaussianWindowHat R p) =
      fun p : Vec4 => (Real.pi ^ 2 * R ^ 4) * Real.exp (-((R ^ 2 / 4) * sqNorm4 p)) := by
    funext p
    unfold gaussianWindowHat
    congr 2
    ring
  rw [hrew]
  exact (integrable_gaussian_4d (by positivity : 0 < R ^ 2 / 4)).const_mul _

/-- Exact evaluation of the 4D Gaussian-windowed massive-correlator integral in terms of
`z = R² m_K² / 4` and `expIntE1` / `expIntEi` (`R > 0`, `mK > 0`), proved via Schwinger
parameterization and 4D Fubini/Tonelli. -/
theorem gaussianSusceptibility_eq_expInt (χ₀ : ℝ) {R mK : ℝ} (hR : 0 < R) (hmK : 0 < mK) :
    let z : ℝ := R ^ 2 * mK ^ 2 / 4
    gaussianSusceptibility χ₀ R mK = χ₀ * (1 - z + z ^ 2 * Real.exp z * expIntE1 z) ∧
    gaussianSusceptibility χ₀ R mK = χ₀ * (1 - z - z ^ 2 * Real.exp z * expIntEi (-z)) := by
  intro z
  have hz : 0 < z := by dsimp only [z]; positivity
  -- Step 1: Split `p² / (p² + mK²) = 1 - mK² / (p² + mK²)`.
  have hsplit : ∀ p : Vec4,
      gaussianWindowHat R p * massiveKernel mK p =
        gaussianWindowHat R p -
          mK ^ 2 * (gaussianWindowHat R p * (sqNorm4 p + mK ^ 2)⁻¹) := by
    intro p
    have hden : 0 < sqNorm4 p + mK ^ 2 := by linarith [sqNorm4_nonneg p, sq_pos_of_pos hmK]
    unfold massiveKernel
    field_simp [hden.ne']
    ring
  have hint_sub :
      Integrable (fun p : Vec4 => gaussianWindowHat R p * (sqNorm4 p + mK ^ 2)⁻¹)
        (volume : Measure Vec4) := by
    refine ((integrable_gaussianWindowHat hR).const_mul (mK ^ 2)⁻¹).mono' ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_sqNorm4).div_const 4).neg)).mul
        ((continuous_sqNorm4.add continuous_const).inv₀ fun p =>
          (by linarith [sqNorm4_nonneg p, sq_pos_of_pos hmK] : sqNorm4 p + mK ^ 2 ≠ 0))).aestronglyMeasurable
    · filter_upwards with p
      have hden : mK ^ 2 ≤ sqNorm4 p + mK ^ 2 := by linarith [sqNorm4_nonneg p]
      have hpos : 0 < gaussianWindowHat R p := gaussianWindowHat_pos hR p
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos.le (inv_nonneg.mpr (by linarith [sq_pos_of_pos hmK]))),
        mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hmK) hden) hpos.le
  -- Step 2: Schwinger integral on `Vec4 × Ioi 0`.
  let μp : Measure Vec4 := volume
  let νs : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : Vec4 → ℝ → ℝ := fun p s =>
    Real.exp (-((R ^ 2 / 4 + s) * sqNorm4 p + mK ^ 2 * s))
  have hΦ_inner : ∀ p : Vec4,
      (∫ s in Ioi (0 : ℝ), Φ p s) =
        Real.exp (-(R ^ 2 * sqNorm4 p / 4)) * (sqNorm4 p + mK ^ 2)⁻¹ := by
    intro p
    have hrew : (fun s : ℝ => Φ p s) =
        fun s : ℝ => Real.exp (-(R ^ 2 * sqNorm4 p / 4)) * Real.exp (-((sqNorm4 p + mK ^ 2) * s)) := by
      funext s
      dsimp only [Φ]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hrew, integral_const_mul,
      integral_exp_neg_mul_Ioi (by linarith [sqNorm4_nonneg p, sq_pos_of_pos hmK])]
  have hΦ_int : Integrable (Function.uncurry Φ) (μp.prod νs) := by
    have hdom : Integrable
        (fun q : Vec4 × ℝ => Real.exp (-((R ^ 2 / 4) * sqNorm4 q.1)) * Real.exp (-(mK ^ 2 * q.2)))
        (μp.prod νs) :=
      (integrable_gaussian_4d (by positivity : 0 < R ^ 2 / 4)).mul_prod
        (integrableOn_exp_neg_mul_Ioi (sq_pos_of_pos hmK))
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous (Function.uncurry Φ) := by
        unfold Function.uncurry
        dsimp only [Φ]
        have h1 : Continuous (fun q : Vec4 × ℝ => (R ^ 2 / 4 + q.2) * sqNorm4 q.1 + mK ^ 2 * q.2) :=
          ((continuous_const.add continuous_snd).mul (continuous_sqNorm4.comp continuous_fst)).add
            (continuous_const.mul continuous_snd)
        exact Real.continuous_exp.comp h1.neg
      exact hcont.aestronglyMeasurable
    · have hmeas_prod : ∀ᵐ q : Vec4 × ℝ ∂(μp.prod νs), 0 < q.2 := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_snd)]
        exact Filter.Eventually.of_forall fun _ => ae_restrict_mem measurableSet_Ioi
      filter_upwards [hmeas_prod] with q hq
      dsimp only [Function.uncurry, Φ]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ sqNorm4 q.1 := sqNorm4_nonneg q.1
      nlinarith
  have hswap : (∫ p : Vec4, ∫ s in Ioi (0 : ℝ), Φ p s) =
      ∫ s in Ioi (0 : ℝ), ∫ p : Vec4, Φ p s :=
    integral_integral_swap hΦ_int
  have hΦ_outer :
      (∫ s in Ioi (0 : ℝ), ∫ p : Vec4, Φ p s) =
        Real.pi ^ 2 * ∫ s in Ioi (0 : ℝ), Real.exp (-(mK ^ 2 * s)) / (R ^ 2 / 4 + s) ^ 2 := by
    have hinner : ∀ s ∈ Ioi (0 : ℝ),
        (∫ p : Vec4, Φ p s) = Real.pi ^ 2 * (Real.exp (-(mK ^ 2 * s)) / (R ^ 2 / 4 + s) ^ 2) := by
      intro s hs
      have hs_pos : 0 < s := hs
      have ha : 0 < R ^ 2 / 4 + s := by positivity
      have hrew : (fun p : Vec4 => Φ p s) =
          fun p : Vec4 => Real.exp (-(mK ^ 2 * s)) * Real.exp (-((R ^ 2 / 4 + s) * sqNorm4 p)) := by
        funext p
        dsimp only [Φ]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hrew, integral_const_mul, integral_gaussian_4d ha]
      field_simp [ha.ne']
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  -- Step 3: Change variables `t = mK² * (R² / 4 + s) = z + mK² * s` and apply IBP.
  have hsub_int :
      (∫ s in Ioi (0 : ℝ), Real.exp (-(mK ^ 2 * s)) / (R ^ 2 / 4 + s) ^ 2) =
        mK ^ 2 * Real.exp z * (Real.exp (-z) / z - expIntE1 z) := by
    have hstep1 :
        (∫ s in Ioi (0 : ℝ), Real.exp (-(mK ^ 2 * s)) / (R ^ 2 / 4 + s) ^ 2) =
          mK ^ 4 * Real.exp z * ∫ s in Ioi (0 : ℝ), Real.exp (-(mK ^ 2 * s + z)) / (mK ^ 2 * s + z) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hm_ne : mK ≠ 0 := hmK.ne'
      have hden1 : R ^ 2 / 4 + s ≠ 0 := by
        have hs' : 0 < s := hs
        positivity
      have hlin : mK ^ 2 * s + z = mK ^ 2 * (R ^ 2 / 4 + s) := by dsimp only [z]; ring
      rw [hlin, mul_pow]
      have hexp_eq : Real.exp z * Real.exp (-(mK ^ 2 * (R ^ 2 / 4 + s))) = Real.exp (-(mK ^ 2 * s)) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [z]
        ring
      calc
        Real.exp (-(mK ^ 2 * s)) / (R ^ 2 / 4 + s) ^ 2
            = (Real.exp z * Real.exp (-(mK ^ 2 * (R ^ 2 / 4 + s)))) / (R ^ 2 / 4 + s) ^ 2 := by
              rw [hexp_eq]
        _ = mK ^ 4 * Real.exp z *
              (Real.exp (-(mK ^ 2 * (R ^ 2 / 4 + s))) / ((mK ^ 2) ^ 2 * (R ^ 2 / 4 + s) ^ 2)) := by
              field_simp [hm_ne, hden1]
    have hstep2 :
        (∫ s in Ioi (0 : ℝ), Real.exp (-(mK ^ 2 * s + z)) / (mK ^ 2 * s + z) ^ 2) =
          (mK ^ 2)⁻¹ * ∫ t in Ioi z, Real.exp (-t) / t ^ 2 := by
      have hmul := integral_comp_mul_left_Ioi
        (fun u : ℝ => Real.exp (-(u + z)) / (u + z) ^ 2) (0 : ℝ) (sq_pos_of_pos hmK)
      simp only [mul_zero, smul_eq_mul] at hmul
      rw [hmul, integral_comp_add_right_Ioi (fun t : ℝ => Real.exp (-t) / t ^ 2) z]
    rw [hstep1, hstep2, integral_exp_neg_div_sq_Ioi hz]
    have hm_ne : mK ≠ 0 := hmK.ne'
    field_simp [hm_ne]
  -- Step 4: Assemble the exact formula.
  have hmain :
      gaussianSusceptibility χ₀ R mK = χ₀ * (1 - z + z ^ 2 * Real.exp z * expIntE1 z) := by
    unfold gaussianSusceptibility
    have h1 :
        (∫ p : Vec4, gaussianWindowHat R p * massiveKernel mK p) =
          (∫ p : Vec4, gaussianWindowHat R p) -
            mK ^ 2 * ∫ p : Vec4, gaussianWindowHat R p * (sqNorm4 p + mK ^ 2)⁻¹ := by
      have hfn : (fun p : Vec4 => gaussianWindowHat R p * massiveKernel mK p) =
          fun p : Vec4 => gaussianWindowHat R p -
            mK ^ 2 * (gaussianWindowHat R p * (sqNorm4 p + mK ^ 2)⁻¹) := funext hsplit
      rw [hfn, integral_sub (integrable_gaussianWindowHat hR) (hint_sub.const_mul _),
        integral_const_mul]
    have h2 :
        (∫ p : Vec4, gaussianWindowHat R p * (sqNorm4 p + mK ^ 2)⁻¹) =
          Real.pi ^ 2 * R ^ 4 * (∫ p : Vec4, ∫ s in Ioi (0 : ℝ), Φ p s) := by
      rw [← integral_const_mul]
      congr 1
      funext p
      rw [hΦ_inner p]
      unfold gaussianWindowHat
      ring
    rw [h1, h2, hswap, hΦ_outer, hsub_int]
    have hnorm := integral_gaussianWindowHat hR
    have hhat : (∫ p : Vec4, gaussianWindowHat R p) = (2 * Real.pi) ^ 4 := by
      have hpi : (2 * Real.pi) ^ 4 ≠ 0 := by positivity
      calc
        (∫ p : Vec4, gaussianWindowHat R p)
            = (2 * Real.pi) ^ 4 * (((2 * Real.pi) ^ 4)⁻¹ * ∫ p : Vec4, gaussianWindowHat R p) := by
              field_simp [hpi]
        _ = (2 * Real.pi) ^ 4 * 1 := by rw [hnorm]
        _ = (2 * Real.pi) ^ 4 := mul_one _
    rw [hhat]
    have hexp_cancel : Real.exp z * Real.exp (-z) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hRne : R ≠ 0 := hR.ne'
    have hmne : mK ≠ 0 := hmK.ne'
    have hzne : z ≠ 0 := hz.ne'
    have hprod_eq :
        ((2 * Real.pi) ^ 4)⁻¹ *
          (mK ^ 2 * (Real.pi ^ 2 * R ^ 4 * (Real.pi ^ 2 * (mK ^ 2 * Real.exp z * (Real.exp (-z) / z - expIntE1 z))))) =
          z - z ^ 2 * Real.exp z * expIntE1 z := by
      have hpref :
          ((2 * Real.pi) ^ 4)⁻¹ * (mK ^ 2 * (Real.pi ^ 2 * R ^ 4 * (Real.pi ^ 2 * mK ^ 2))) = z ^ 2 := by
        dsimp only [z]
        field_simp [hpi]
        ring
      calc
        ((2 * Real.pi) ^ 4)⁻¹ *
            (mK ^ 2 * (Real.pi ^ 2 * R ^ 4 * (Real.pi ^ 2 * (mK ^ 2 * Real.exp z * (Real.exp (-z) / z - expIntE1 z)))))
            = (((2 * Real.pi) ^ 4)⁻¹ * (mK ^ 2 * (Real.pi ^ 2 * R ^ 4 * (Real.pi ^ 2 * mK ^ 2)))) *
                (Real.exp z * (Real.exp (-z) / z - expIntE1 z)) := by ring
        _ = z ^ 2 * (Real.exp z * (Real.exp (-z) / z - expIntE1 z)) := by rw [hpref]
        _ = z ^ 2 * ((Real.exp z * Real.exp (-z)) / z - Real.exp z * expIntE1 z) := by ring
        _ = z ^ 2 * (1 / z - Real.exp z * expIntE1 z) := by rw [hexp_cancel]
        _ = z - z ^ 2 * Real.exp z * expIntE1 z := by field_simp [hzne]
    calc
      χ₀ * ((2 * Real.pi) ^ 4)⁻¹ *
          ((2 * Real.pi) ^ 4 -
            mK ^ 2 * (Real.pi ^ 2 * R ^ 4 * (Real.pi ^ 2 * (mK ^ 2 * Real.exp z * (Real.exp (-z) / z - expIntE1 z)))))
          = χ₀ * (((2 * Real.pi) ^ 4)⁻¹ * (2 * Real.pi) ^ 4 -
              ((2 * Real.pi) ^ 4)⁻¹ *
                (mK ^ 2 * (Real.pi ^ 2 * R ^ 4 * (Real.pi ^ 2 * (mK ^ 2 * Real.exp z * (Real.exp (-z) / z - expIntE1 z)))))) := by
            ring
      _ = χ₀ * (1 - (z - z ^ 2 * Real.exp z * expIntE1 z)) := by
            rw [inv_mul_cancel₀ (by positivity : (2 * Real.pi) ^ 4 ≠ 0), hprod_eq]
      _ = χ₀ * (1 - z + z ^ 2 * Real.exp z * expIntE1 z) := by ring
  refine ⟨hmain, ?_⟩
  rw [hmain, expIntEi_neg]
  ring

/-- Exact closed-form identity for the 1D radial shape function `susceptibilityShape z` (`z > 0`),
by polynomial long division `u² / (u + z) = u - z + z² / (u + z)`. -/
theorem susceptibilityShape_eq_expInt {z : ℝ} (hz : 0 < z) :
    susceptibilityShape z = 1 - z + z ^ 2 * Real.exp z * expIntE1 z ∧
    susceptibilityShape z = 1 - z - z ^ 2 * Real.exp z * expIntEi (-z) := by
  have hsplit : ∀ u ∈ Ioi (0 : ℝ),
      u ^ 2 / (u + z) * Real.exp (-u) =
        (u * Real.exp (-u) - z * Real.exp (-u)) + z ^ 2 * (Real.exp (-u) / (u + z)) := by
    intro u hu
    have hpos : 0 < u + z := by linarith [mem_Ioi.mp hu]
    field_simp [hpos.ne']
    ring
  have h1 : susceptibilityShape z = 1 - z + z ^ 2 * Real.exp z * expIntE1 z := by
    have hint1 : IntegrableOn (fun u : ℝ => z * Real.exp (-u)) (Ioi (0 : ℝ)) :=
      integrableOn_Ioi_exp_neg.const_mul z
    have hint_sub : IntegrableOn (fun u : ℝ => u * Real.exp (-u) - z * Real.exp (-u)) (Ioi (0 : ℝ)) :=
      integrableOn_Ioi_mul_exp_neg.sub hint1
    have hint2 : IntegrableOn (fun u : ℝ => z ^ 2 * (Real.exp (-u) / (u + z))) (Ioi (0 : ℝ)) :=
      (integrableOn_Ioi_exp_neg_div_add hz).const_mul (z ^ 2)
    unfold susceptibilityShape
    rw [setIntegral_congr_fun measurableSet_Ioi hsplit,
      integral_add hint_sub hint2,
      integral_sub integrableOn_Ioi_mul_exp_neg hint1,
      integral_const_mul, integral_const_mul,
      integral_Ioi_mul_exp_neg, integral_Ioi_exp_neg, integral_Ioi_exp_neg_div_add z]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, expIntEi_neg]
  ring

/-- Identification of the 4D Gaussian-windowed massive-correlator integral with the 1D shape
function `χ₀ * susceptibilityShape (R² m_K² / 4)` for all `R > 0` and `mK > 0`. -/
theorem gaussianSusceptibility_eq_shape (χ₀ : ℝ) {R mK : ℝ} (hR : 0 < R) (hmK : 0 < mK) :
    gaussianSusceptibility χ₀ R mK = χ₀ * susceptibilityShape (R ^ 2 * mK ^ 2 / 4) := by
  have h1 := (gaussianSusceptibility_eq_expInt χ₀ hR hmK).1
  have h2 := (susceptibilityShape_eq_expInt (by positivity : 0 < R ^ 2 * mK ^ 2 / 4)).1
  rw [h1, h2]

/-- Comparison with printed `#EQ-101` (`cpconservation.tex` L1127): once `m = m_K` (and using
the centered Gaussian window `exp(-r²/R²)` rather than the printed `exp(-R²/r²)`), the printed
sign and prefactor in `#EQ-101` match `gaussianSusceptibility χ₀ R mK` identically for all
`R > 0`, `mK > 0`, and `χ₀ : ℝ`. -/
theorem printedEQ101_eq_gaussianSusceptibility (χ₀ : ℝ) {R mK : ℝ}
    (hR : 0 < R) (hmK : 0 < mK) :
    printedEQ101 χ₀ R mK mK = gaussianSusceptibility χ₀ R mK := by
  rw [(gaussianSusceptibility_eq_expInt χ₀ hR hmK).2]
  unfold printedEQ101
  ring

/-! ## Section 4: Bounds, monotonicity, asymptotics, limits, and `y`-dependence -/

theorem integrableOn_susceptibilityShape_integrand {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun u : ℝ => u ^ 2 / (u + z) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_mul_exp_neg.mono' ?_ ?_
  · exact (((continuousOn_id.pow 2).div (continuousOn_id.add continuousOn_const)
      fun u hu => (by linarith [mem_Ioi.mp hu] : u + z ≠ 0)).mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hden : 0 < u + z := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hden.le) (Real.exp_pos _).le)]
    have hfrac : u ^ 2 / (u + z) ≤ u := by
      rw [div_le_iff₀ hden]
      nlinarith
    exact mul_le_mul_of_nonneg_right hfrac (Real.exp_pos _).le

/-- Exact strict small-`z` and global bounds for all `z > 0`:
`0 < susceptibilityShape z`, `1 - z < susceptibilityShape z`, and `susceptibilityShape z < 1`. -/
theorem susceptibilityShape_bounds {z : ℝ} (hz : 0 < z) :
    0 < susceptibilityShape z ∧
    1 - z < susceptibilityShape z ∧
    susceptibilityShape z < 1 := by
  have hpos : 0 < susceptibilityShape z := by
    unfold susceptibilityShape
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      (integrableOn_susceptibilityShape_integrand hz)).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith [mem_Ioi.mp hu])) (Real.exp_pos _).le
    · have hsub : Ioi (0 : ℝ) ⊆
          Function.support (fun u : ℝ => u ^ 2 / (u + z) * Real.exp (-u)) ∩ Ioi (0 : ℝ) := by
        intro u hu
        refine ⟨?_, hu⟩
        have hu' : 0 < u := hu
        exact (mul_pos (div_pos (sq_pos_of_pos hu') (by linarith)) (Real.exp_pos _)).ne'
      have hvol : (volume : Measure ℝ) (Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
      exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)
  have hlower : 1 - z < susceptibilityShape z := by
    rw [(susceptibilityShape_eq_expInt hz).1]
    have hterm : 0 < z ^ 2 * Real.exp z * expIntE1 z :=
      mul_pos (mul_pos (sq_pos_of_pos hz) (Real.exp_pos z)) (expIntE1_pos hz)
    linarith
  have hupper : susceptibilityShape z < 1 := by
    have hdiff : 1 - susceptibilityShape z =
        ∫ u in Ioi (0 : ℝ), z * u / (u + z) * Real.exp (-u) := by
      rw [← integral_Ioi_mul_exp_neg]
      unfold susceptibilityShape
      rw [← integral_sub integrableOn_Ioi_mul_exp_neg (integrableOn_susceptibilityShape_integrand hz)]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hden : 0 < u + z := by linarith [mem_Ioi.mp hu]
      field_simp [hden.ne']
      ring
    have hint_diff : IntegrableOn (fun u : ℝ => z * u / (u + z) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
      have hsub : IntegrableOn (fun u : ℝ => u * Real.exp (-u) - u ^ 2 / (u + z) * Real.exp (-u)) (Ioi (0 : ℝ)) :=
        integrableOn_Ioi_mul_exp_neg.sub (integrableOn_susceptibilityShape_integrand hz)
      refine hsub.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hden : 0 < u + z := by linarith [mem_Ioi.mp hu]
      field_simp [hden.ne']
      ring
    have hdiff_pos : 0 < 1 - susceptibilityShape z := by
      rw [hdiff]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_diff).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu' : 0 < u := hu
        exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le
      · have hsub : Ioi (0 : ℝ) ⊆
            Function.support (fun u : ℝ => z * u / (u + z) * Real.exp (-u)) ∩ Ioi (0 : ℝ) := by
          intro u hu
          refine ⟨?_, hu⟩
          have hu' : 0 < u := hu
          exact (mul_pos (div_pos (mul_pos hz hu') (by linarith)) (Real.exp_pos _)).ne'
        have hvol : (volume : Measure ℝ) (Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
        exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)
    linarith
  exact ⟨hpos, hlower, hupper⟩

/-- `susceptibilityShape` is strictly decreasing on `(0, +∞)`. -/
theorem susceptibilityShape_strictAntiOn : StrictAntiOn susceptibilityShape (Ioi (0 : ℝ)) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have h1 : 0 < z₁ := hz₁
  have h2 : 0 < z₂ := hz₂
  have hdiff : susceptibilityShape z₁ - susceptibilityShape z₂ =
      ∫ u in Ioi (0 : ℝ), (z₂ - z₁) * u ^ 2 / ((u + z₁) * (u + z₂)) * Real.exp (-u) := by
    unfold susceptibilityShape
    rw [← integral_sub (integrableOn_susceptibilityShape_integrand h1)
      (integrableOn_susceptibilityShape_integrand h2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have hd1 : 0 < u + z₁ := by linarith
    have hd2 : 0 < u + z₂ := by linarith
    field_simp [hd1.ne', hd2.ne']
    ring
  have hint : IntegrableOn
      (fun u : ℝ => (z₂ - z₁) * u ^ 2 / ((u + z₁) * (u + z₂)) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    have hsub : IntegrableOn
        (fun u : ℝ => u ^ 2 / (u + z₁) * Real.exp (-u) - u ^ 2 / (u + z₂) * Real.exp (-u))
        (Ioi (0 : ℝ)) :=
      (integrableOn_susceptibilityShape_integrand h1).sub
        (integrableOn_susceptibilityShape_integrand h2)
    refine hsub.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : 0 < u := hu
    have hd1 : 0 < u + z₁ := by linarith
    have hd2 : 0 < u + z₂ := by linarith
    field_simp [hd1.ne', hd2.ne']
    ring
  have hpos : 0 < susceptibilityShape z₁ - susceptibilityShape z₂ := by
    rw [hdiff]
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (by linarith) (by linarith))) (Real.exp_pos _).le
    · have hsub : Ioi (0 : ℝ) ⊆
          Function.support (fun u : ℝ => (z₂ - z₁) * u ^ 2 / ((u + z₁) * (u + z₂)) * Real.exp (-u)) ∩
            Ioi (0 : ℝ) := by
        intro u hu
        refine ⟨?_, hu⟩
        have hu' : 0 < u := hu
        exact (mul_pos (div_pos (mul_pos (by linarith) (sq_pos_of_pos hu'))
          (mul_pos (by linarith) (by linarith))) (Real.exp_pos _)).ne'
      have hvol : (volume : Measure ℝ) (Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
      exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)
  linarith

/-- Universal strict large-`z` two-sided asymptotic bounds for all `z > 0`:
`2 / z - 6 / z² < susceptibilityShape z < 2 / z`. -/
theorem susceptibilityShape_large_z_bounds {z : ℝ} (hz : 0 < z) :
    2 / z - 6 / z ^ 2 < susceptibilityShape z ∧ susceptibilityShape z < 2 / z := by
  have hupper_diff : 2 / z - susceptibilityShape z =
      ∫ u in Ioi (0 : ℝ), u ^ 3 / (z * (u + z)) * Real.exp (-u) := by
    have h2 : 2 / z = ∫ u in Ioi (0 : ℝ), z⁻¹ * (u ^ 2 * Real.exp (-u)) := by
      rw [integral_const_mul, integral_Ioi_sq_mul_exp_neg, div_eq_inv_mul]
    rw [h2]
    unfold susceptibilityShape
    rw [← integral_sub (integrableOn_Ioi_sq_mul_exp_neg.const_mul z⁻¹)
      (integrableOn_susceptibilityShape_integrand hz)]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hden : 0 < u + z := by linarith [mem_Ioi.mp hu]
    field_simp [hz.ne', hden.ne']
    ring
  have hint_rem : IntegrableOn (fun u : ℝ => u ^ 3 / (z * (u + z)) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
    have hsub : IntegrableOn
        (fun u : ℝ => z⁻¹ * (u ^ 2 * Real.exp (-u)) - u ^ 2 / (u + z) * Real.exp (-u))
        (Ioi (0 : ℝ)) :=
      (integrableOn_Ioi_sq_mul_exp_neg.const_mul z⁻¹).sub
        (integrableOn_susceptibilityShape_integrand hz)
    refine hsub.congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hden : 0 < u + z := by linarith [mem_Ioi.mp hu]
    field_simp [hz.ne', hden.ne']
    ring
  have hupper : susceptibilityShape z < 2 / z := by
    have hpos : 0 < 2 / z - susceptibilityShape z := by
      rw [hupper_diff]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_rem).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu' : 0 < u := hu
        exact mul_nonneg (div_nonneg (pow_nonneg hu'.le 3) (mul_nonneg hz.le (by linarith)))
          (Real.exp_pos _).le
      · have hsub : Ioi (0 : ℝ) ⊆
            Function.support (fun u : ℝ => u ^ 3 / (z * (u + z)) * Real.exp (-u)) ∩ Ioi (0 : ℝ) := by
          intro u hu
          refine ⟨?_, hu⟩
          have hu' : 0 < u := hu
          exact (mul_pos (div_pos (pow_pos hu' 3) (mul_pos hz (by linarith))) (Real.exp_pos _)).ne'
        have hvol : (volume : Measure ℝ) (Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
        exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)
    linarith
  have hlower : 2 / z - 6 / z ^ 2 < susceptibilityShape z := by
    have h6 : 6 / z ^ 2 = ∫ u in Ioi (0 : ℝ), (z ^ 2)⁻¹ * (u ^ 3 * Real.exp (-u)) := by
      rw [integral_const_mul, integral_Ioi_cube_mul_exp_neg, div_eq_inv_mul]
    have hgap : 6 / z ^ 2 - (2 / z - susceptibilityShape z) =
        ∫ u in Ioi (0 : ℝ), u ^ 4 / (z ^ 2 * (u + z)) * Real.exp (-u) := by
      rw [h6, hupper_diff, ← integral_sub (integrableOn_Ioi_cube_mul_exp_neg.const_mul (z ^ 2)⁻¹) hint_rem]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
      have hden : 0 < u + z := by linarith [mem_Ioi.mp hu]
      field_simp [hz.ne', hden.ne']
      ring
    have hint_gap : IntegrableOn (fun u : ℝ => u ^ 4 / (z ^ 2 * (u + z)) * Real.exp (-u)) (Ioi (0 : ℝ)) := by
      have hsub : IntegrableOn
          (fun u : ℝ => (z ^ 2)⁻¹ * (u ^ 3 * Real.exp (-u)) - u ^ 3 / (z * (u + z)) * Real.exp (-u))
          (Ioi (0 : ℝ)) :=
        (integrableOn_Ioi_cube_mul_exp_neg.const_mul (z ^ 2)⁻¹).sub hint_rem
      refine hsub.congr_fun (fun u hu => ?_) measurableSet_Ioi
      have hden : 0 < u + z := by linarith [mem_Ioi.mp hu]
      field_simp [hz.ne', hden.ne']
      ring
    have hgap_pos : 0 < 6 / z ^ 2 - (2 / z - susceptibilityShape z) := by
      rw [hgap]
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_gap).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu' : 0 < u := hu
        exact mul_nonneg (div_nonneg (pow_nonneg hu'.le 4) (mul_nonneg (sq_nonneg z) (by linarith)))
          (Real.exp_pos _).le
      · have hsub : Ioi (0 : ℝ) ⊆
            Function.support (fun u : ℝ => u ^ 4 / (z ^ 2 * (u + z)) * Real.exp (-u)) ∩ Ioi (0 : ℝ) := by
          intro u hu
          refine ⟨?_, hu⟩
          have hu' : 0 < u := hu
          exact (mul_pos (div_pos (pow_pos hu' 4) (mul_pos (sq_pos_of_pos hz) (by linarith)))
            (Real.exp_pos _)).ne'
        have hvol : (volume : Measure ℝ) (Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
        exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < ⊤) (hvol ▸ measure_mono hsub)
    linarith
  exact ⟨hlower, hupper⟩

/-- Small-`z` limit: `susceptibilityShape z → 1` as `z → 0⁺`. -/
theorem tendsto_susceptibilityShape_zero_right :
    Tendsto susceptibilityShape (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlow : Tendsto (fun z : ℝ => 1 - z) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h0 : Tendsto (fun z : ℝ => z) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (susceptibilityShape_bounds hz).2.1.le
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (susceptibilityShape_bounds hz).2.2.le

/-- Large-`z` limit: `susceptibilityShape z → 0` as `z → +∞`. -/
theorem tendsto_susceptibilityShape_atTop :
    Tendsto susceptibilityShape atTop (𝓝 0) := by
  have hhi : Tendsto (fun z : ℝ => 2 / z) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z hz
    exact (susceptibilityShape_bounds hz).1.le
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z hz
    exact (susceptibilityShape_large_z_bounds hz).2.le

/-- Exact leading large-`z` asymptotic coefficient: `z * susceptibilityShape z → 2` as `z → +∞`
(by `gaussianSusceptibility_eq_shape`, for fixed `mK > 0` and any `χ₀ : ℝ`,
`R² * mK² * gaussianSusceptibility χ₀ R mK → 8 * χ₀` as `R → +∞`). -/
theorem tendsto_mul_susceptibilityShape_atTop :
    Tendsto (fun z : ℝ => z * susceptibilityShape z) atTop (𝓝 2) := by
  have hlow : Tendsto (fun z : ℝ => 2 - 6 / z) atTop (𝓝 2) := by
    have h6 : Tendsto (fun z : ℝ => 6 / z) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (6 : ℝ)
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z hz
    have hz' : 0 < z := hz
    have hb := (susceptibilityShape_large_z_bounds hz').1
    have hmul : z * (2 / z - 6 / z ^ 2) < z * susceptibilityShape z :=
      mul_lt_mul_of_pos_left hb hz'
    have heq : z * (2 / z - 6 / z ^ 2) = 2 - 6 / z := by
      field_simp [hz'.ne']
    linarith
  · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z hz
    have hz' : 0 < z := hz
    have hb := (susceptibilityShape_large_z_bounds hz').2
    have hmul : z * susceptibilityShape z < z * (2 / z) :=
      mul_lt_mul_of_pos_left hb hz'
    have heq : z * (2 / z) = 2 := by field_simp [hz'.ne']
    linarith

/-- Small-radius limit (`R ≪ 1 / m_K`, `#CLAIM-135`, `#LIMIT-50`): for fixed `mK > 0`
and any `χ₀ : ℝ`, `gaussianSusceptibility χ₀ R mK → χ₀` as `R → 0⁺`. -/
theorem tendsto_gaussianSusceptibility_small_R (χ₀ : ℝ) {mK : ℝ} (hmK : 0 < mK) :
    Tendsto (fun R : ℝ => gaussianSusceptibility χ₀ R mK) (𝓝[>] (0 : ℝ)) (𝓝 χ₀) := by
  have hz : Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 / 4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun R : ℝ => R ^ 2 * mK ^ 2 / 4) := by fun_prop
      have ht0 : Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 / 4) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact mem_Ioi.mpr (by have hR' : 0 < R := hR; positivity)
  have hcomp := (tendsto_susceptibilityShape_zero_right.comp hz).const_mul χ₀
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  exact (gaussianSusceptibility_eq_shape χ₀ hR hmK).symm

/-- Large-radius limit (`R ≫ 1 / m_K`, `#CLAIM-135`, `#LIMIT-50`): for fixed `mK > 0`
and any `χ₀ : ℝ`, `gaussianSusceptibility χ₀ R mK → 0` as `R → +∞`. -/
theorem tendsto_gaussianSusceptibility_large_R (χ₀ : ℝ) {mK : ℝ} (hmK : 0 < mK) :
    Tendsto (fun R : ℝ => gaussianSusceptibility χ₀ R mK) atTop (𝓝 0) := by
  have hz : Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 / 4) atTop atTop := by
    have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hmul : Tendsto (fun R : ℝ => (mK ^ 2 / 4) * R ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hsq
    refine hmul.congr fun R => by ring
  have hcomp := (tendsto_susceptibilityShape_atTop.comp hz).const_mul χ₀
  rw [mul_zero] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
  exact (gaussianSusceptibility_eq_shape χ₀ hR hmK).symm

/-- Massless limit at fixed `R > 0`: `gaussianSusceptibility χ₀ R mK → χ₀` as `mK → 0⁺`,
contrasting with `tendsto_gaussianSusceptibility_large_R` (non-commuting limit order for `χ₀ ≠ 0`:
`lim_{R → ∞} lim_{mK → 0⁺} = χ₀` vs `lim_{mK → 0⁺} lim_{R → ∞} = 0`). -/
theorem tendsto_gaussianSusceptibility_massless_limit (χ₀ : ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun mK : ℝ => gaussianSusceptibility χ₀ R mK) (𝓝[>] (0 : ℝ)) (𝓝 χ₀) := by
  have hz : Tendsto (fun mK : ℝ => R ^ 2 * mK ^ 2 / 4) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun mK : ℝ => R ^ 2 * mK ^ 2 / 4) := by fun_prop
      have ht0 : Tendsto (fun mK : ℝ => R ^ 2 * mK ^ 2 / 4) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hc.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact ht0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with mK hmK
      exact mem_Ioi.mpr (by have hm' : 0 < mK := hmK; positivity)
  have hcomp := (tendsto_susceptibilityShape_zero_right.comp hz).const_mul χ₀
  rw [mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with mK hmK
  exact (gaussianSusceptibility_eq_shape χ₀ hR hmK).symm

/-- Divergence of the opposite-sign expression `wrongSignShape z = 1 - z + z² e^z Ei(-z)
= 1 - z - z² e^z E₁(z)` to `-∞` as `z → +∞` (showing the sign of the `Ei(-z)` term in
`#EQ-101` is uniquely fixed by large-radius vanishing). -/
theorem tendsto_wrongSignShape_atTop :
    Tendsto wrongSignShape atTop atBot := by
  have hlin : Tendsto (fun z : ℝ => 2 - 2 * z) atTop atBot := by
    have h1 : Tendsto (fun z : ℝ => 2 * z) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_id
    have h2 : Tendsto (fun z : ℝ => -(2 * z)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp h1
    simpa [sub_eq_add_neg, add_comm] using tendsto_atBot_add_const_left atTop (2 : ℝ) h2
  refine tendsto_atBot_mono' atTop ?_ hlin
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with z hz
  have hshape := (susceptibilityShape_eq_expInt hz).1
  have hpos := (susceptibilityShape_bounds hz).1
  unfold wrongSignShape
  rw [expIntEi_neg]
  linarith

/-- Effect of the literal printed mass-symbol mismatch `m⁴` vs `m_K⁴` in `#EQ-101` (L1127):
when `χ₀ ≠ 0`, `mK > 0`, and `m⁴ ≠ mK⁴`, the discrepancy
`|printedEQ101 χ₀ R mK m - gaussianSusceptibility χ₀ R mK|` diverges to `+∞` as `R → +∞`. -/
theorem printedEQ101_mismatched_mass_diverges {χ₀ mK m : ℝ}
    (hχ : χ₀ ≠ 0) (hmK : 0 < mK) (hm : m ^ 4 ≠ mK ^ 4) :
    Tendsto (fun R : ℝ => |printedEQ101 χ₀ R mK m - gaussianSusceptibility χ₀ R mK|)
      atTop atTop := by
  let c : ℝ := |χ₀ * (m ^ 4 / mK ^ 4 - 1)|
  have hc_pos : 0 < c := by
    dsimp only [c]
    apply abs_pos.mpr
    refine mul_ne_zero hχ ?_
    intro hzero
    have h1 : m ^ 4 / mK ^ 4 = 1 := sub_eq_zero.mp hzero
    have hmK4 : mK ^ 4 ≠ 0 := pow_ne_zero 4 hmK.ne'
    exact hm ((div_eq_one_iff_eq hmK4).mp h1)
  have hlow : Tendsto (fun R : ℝ => c * (R ^ 2 * mK ^ 2 / 4 - 1)) atTop atTop := by
    have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
    have hmul : Tendsto (fun R : ℝ => (mK ^ 2 / 4) * R ^ 2) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) hsq
    have hsub : Tendsto (fun R : ℝ => R ^ 2 * mK ^ 2 / 4 - 1) atTop atTop := by
      have h' := tendsto_atTop_add_const_right atTop (-1 : ℝ) hmul
      refine h'.congr fun R => by ring
    exact Tendsto.const_mul_atTop hc_pos hsub
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [Ioi_mem_atTop ((2 : ℝ) / mK)] with R hR_big
  have hR_big' : (2 : ℝ) / mK < R := hR_big
  have hR : 0 < R := lt_trans (div_pos (by norm_num) hmK) hR_big'
  set z : ℝ := R ^ 2 * mK ^ 2 / 4
  have hz : 0 < z := by dsimp only [z]; positivity
  have hz_gt1 : 1 < z := by
    dsimp only [z]
    have h1 : (2 : ℝ) < R * mK := (div_lt_iff₀ hmK).mp hR_big'
    nlinarith
  have hdiff_eq :
      printedEQ101 χ₀ R mK m - gaussianSusceptibility χ₀ R mK =
        χ₀ * (m ^ 4 / mK ^ 4 - 1) * (z ^ 2 * Real.exp z * expIntE1 z) := by
    rw [(gaussianSusceptibility_eq_expInt χ₀ hR hmK).2]
    unfold printedEQ101
    rw [expIntEi_neg]
    have hmK4 : mK ^ 4 ≠ 0 := pow_ne_zero 4 hmK.ne'
    dsimp only [z]
    field_simp [hmK4]
    ring
  rw [hdiff_eq, abs_mul]
  have hze_gt : z - 1 < z ^ 2 * Real.exp z * expIntE1 z := by
    have hshape := (susceptibilityShape_eq_expInt hz).1
    have hpos := (susceptibilityShape_bounds hz).1
    linarith
  have hze_nonneg : 0 ≤ z ^ 2 * Real.exp z * expIntE1 z :=
    mul_nonneg (mul_nonneg (sq_nonneg z) (Real.exp_pos z).le) (expIntE1_pos hz).le
  rw [abs_of_nonneg hze_nonneg]
  exact mul_le_mul_of_nonneg_left hze_gt.le hc_pos.le

/-- Unshifted Gaussian-windowed massive-correlator integral (window centered at `0`,
correlator evaluated at general `y : Vec4`, testing `#LIMIT-49` at `cpconservation.tex` L1125):
`χ₀ * (2π)⁻⁴ * ∫_{ℝ⁴} cexp(i p · y) * gaussianWindowHat R p * massiveKernel mK p dp`. -/
def unshiftedGaussianSusceptibility (χ₀ R mK : ℝ) (y : Vec4) : ℂ :=
  (χ₀ : ℂ) * (((2 * Real.pi) ^ 4 : ℂ)⁻¹) *
    ∫ p : Vec4,
      Complex.exp (Complex.I * (dot4 p y : ℂ)) *
        ((gaussianWindowHat R p * massiveKernel mK p : ℝ) : ℂ)

/-- At `m_K = 0` (`R > 0`), the unshifted window centered at `0` yields `χ₀ * exp(-‖y‖² / R²)`,
showing explicitly why `#LIMIT-49` sets `y = 0` (when the window is not shifted to `x - y`). -/
theorem unshiftedGaussianSusceptibility_massless (χ₀ : ℝ) {R : ℝ} (hR : 0 < R) (y : Vec4) :
    unshiftedGaussianSusceptibility χ₀ R 0 y =
      ((χ₀ * Real.exp (-(sqNorm4 y / R ^ 2)) : ℝ) : ℂ) := by
  unfold unshiftedGaussianSusceptibility
  have hae :
      (fun p : Vec4 =>
          Complex.exp (Complex.I * (dot4 p y : ℂ)) *
            ((gaussianWindowHat R p * massiveKernel 0 p : ℝ) : ℂ)) =ᵐ[volume]
        fun p : Vec4 =>
          ((Real.pi ^ 2 * R ^ 4 : ℝ) : ℂ) *
            ∏ i : Fin 4,
              (Complex.exp (Complex.I * (y i : ℂ) * (p i : ℂ)) *
                Complex.exp (-((R ^ 2 / 4 : ℝ) : ℂ) * (p i : ℂ) ^ 2)) := by
    have h0 : (volume : Measure Vec4) ({0} : Set Vec4) = 0 := by simp
    filter_upwards [compl_mem_ae_iff.mpr h0] with p hp
    have hsq_ne : sqNorm4 p ≠ 0 := fun hsq => hp ((sqNorm4_eq_zero_iff p).mp hsq)
    unfold massiveKernel gaussianWindowHat
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, div_self hsq_ne, mul_one,
      Complex.ofReal_mul]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
    have h1 : (∑ i : Fin 4, Complex.I * (y i : ℂ) * (p i : ℂ)) = Complex.I * (dot4 p y : ℂ) := by
      unfold dot4
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 :
        (∑ i : Fin 4, -((R ^ 2 / 4 : ℝ) : ℂ) * (p i : ℂ) ^ 2) =
          ((-(R ^ 2 * sqNorm4 p / 4) : ℝ) : ℂ) := by
      unfold sqNorm4
      push_cast
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, h2, Complex.ofReal_exp]
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  let f : Fin 4 → ℝ → ℂ := fun i u =>
    Complex.exp (Complex.I * (y i : ℂ) * (u : ℂ)) *
      Complex.exp (-((R ^ 2 / 4 : ℝ) : ℂ) * (u : ℂ) ^ 2)
  have hprod_eq :
      (∫ a : Vec4,
          ∏ i : Fin 4,
            (Complex.exp (Complex.I * (y i : ℂ) * (a i : ℂ)) *
              Complex.exp (-((R ^ 2 / 4 : ℝ) : ℂ) * (a i : ℂ) ^ 2))) =
        ∏ i : Fin 4, ∫ u : ℝ, f i u :=
    integral_fintype_prod_volume_eq_prod f
  rw [hprod_eq]
  dsimp only [f]
  have h1d : ∀ k : ℝ,
      (∫ u : ℝ,
          Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) *
            Complex.exp (-((R ^ 2 / 4 : ℝ) : ℂ) * (u : ℂ) ^ 2)) =
        ((2 * Real.sqrt Real.pi / R * Real.exp (-(k ^ 2 / R ^ 2)) : ℝ) : ℂ) := by
    intro k
    have hb : 0 < ((R ^ 2 / 4 : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
    rw [fourierIntegral_gaussian hb (k : ℂ)]
    have hpow : ((Real.pi : ℂ) / ((R ^ 2 / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        ((2 * Real.sqrt Real.pi / R : ℝ) : ℂ) := by
      have hdiv : ((Real.pi : ℂ) / ((R ^ 2 / 4 : ℝ) : ℂ)) = ((4 * Real.pi / R ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
        field_simp [hRne]
      rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi / R ^ 2),
        ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hR.le]
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
    have hexp : Complex.exp (-(k : ℂ) ^ 2 / (4 * ((R ^ 2 / 4 : ℝ) : ℂ))) =
        ((Real.exp (-(k ^ 2 / R ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      field_simp [hRne]
    rw [hpow, hexp, Complex.ofReal_mul]
  simp_rw [h1d]
  rw [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin,
    ← Real.exp_sum]
  have hsum : (∑ i : Fin 4, -((y i) ^ 2 / R ^ 2)) = -(sqNorm4 y / R ^ 2) := by
    unfold sqNorm4
    rw [Finset.sum_div, Finset.sum_neg_distrib]
  have hpref : (2 * Real.sqrt Real.pi / R) ^ 4 = 16 * Real.pi ^ 2 / R ^ 4 := by
    have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc
      (2 * Real.sqrt Real.pi / R) ^ 4 = 16 * (Real.sqrt Real.pi ^ 2) ^ 2 / R ^ 4 := by ring
      _ = 16 * Real.pi ^ 2 / R ^ 4 := by rw [hsq]
  rw [hsum, hpref]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hpi, hRne]
  ring

/-- Uniform bound for the unshifted window (`y : Vec4`, `R > 0`, `mK > 0`):
`‖unshiftedGaussianSusceptibility χ₀ R mK y‖ ≤ |χ₀| * susceptibilityShape (R² m_K² / 4)`. -/
theorem norm_unshiftedGaussianSusceptibility_le (χ₀ : ℝ) {R mK : ℝ}
    (hR : 0 < R) (hmK : 0 < mK) (y : Vec4) :
    ‖unshiftedGaussianSusceptibility χ₀ R mK y‖ ≤
      |χ₀| * susceptibilityShape (R ^ 2 * mK ^ 2 / 4) := by
  have hkern_nonneg : ∀ p : Vec4, 0 ≤ gaussianWindowHat R p * massiveKernel mK p := fun p =>
    mul_nonneg (gaussianWindowHat_pos hR p).le
      (div_nonneg (sqNorm4_nonneg p) (by linarith [sqNorm4_nonneg p, sq_pos_of_pos hmK]))
  have hkern_int : Integrable (fun p : Vec4 => gaussianWindowHat R p * massiveKernel mK p)
      (volume : Measure Vec4) := by
    refine (integrable_gaussianWindowHat hR).mono' ?_ ?_
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_sqNorm4).div_const 4).neg)).mul
        (continuous_sqNorm4.div (continuous_sqNorm4.add continuous_const) fun p =>
          (by linarith [sqNorm4_nonneg p, sq_pos_of_pos hmK] : sqNorm4 p + mK ^ 2 ≠ 0))).aestronglyMeasurable
    · filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (hkern_nonneg p)]
      have hle1 : massiveKernel mK p ≤ 1 := by
        unfold massiveKernel
        rw [div_le_one (by linarith [sqNorm4_nonneg p, sq_pos_of_pos hmK])]
        linarith [sq_pos_of_pos hmK]
      simpa using mul_le_mul_of_nonneg_left hle1 (gaussianWindowHat_pos hR p).le
  have hnorm_eq :
      ∀ p : Vec4,
        ‖Complex.exp (Complex.I * (dot4 p y : ℂ)) *
            ((gaussianWindowHat R p * massiveKernel mK p : ℝ) : ℂ)‖ =
          gaussianWindowHat R p * massiveKernel mK p := by
    intro p
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hkern_nonneg p)]
    have hphase : ‖Complex.exp (Complex.I * (dot4 p y : ℂ))‖ = 1 := by
      rw [mul_comm]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hphase, one_mul]
  have hle_int :
      ‖∫ p : Vec4,
          Complex.exp (Complex.I * (dot4 p y : ℂ)) *
            ((gaussianWindowHat R p * massiveKernel mK p : ℝ) : ℂ)‖ ≤
        ∫ p : Vec4, gaussianWindowHat R p * massiveKernel mK p := by
    have h1 := norm_integral_le_integral_norm
      (f := fun p : Vec4 =>
        Complex.exp (Complex.I * (dot4 p y : ℂ)) *
          ((gaussianWindowHat R p * massiveKernel mK p : ℝ) : ℂ))
      (μ := (volume : Measure Vec4))
    simpa only [hnorm_eq] using h1
  have hpos_int :
      ((2 * Real.pi) ^ 4)⁻¹ * ∫ p : Vec4, gaussianWindowHat R p * massiveKernel mK p =
        susceptibilityShape (R ^ 2 * mK ^ 2 / 4) := by
    have h := gaussianSusceptibility_eq_shape 1 hR hmK
    unfold gaussianSusceptibility at h
    simpa only [one_mul] using h
  unfold unshiftedGaussianSusceptibility
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_inv]
  have hnorm2pi : ‖((2 * Real.pi) ^ 4 : ℂ)‖ = (2 * Real.pi) ^ 4 := by
    have hcast : ((2 * Real.pi) ^ 4 : ℂ) = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm2pi, ← hpos_int, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (by positivity))) (abs_nonneg χ₀)

/-! ## Section 5: Literature provenance records (`Ai:2024cnp`) -/

/-- Provenance record for `Ai:2024cnp#EQ-98` (`cpconservation.tex` L1106–1109). -/
def eq98_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-98"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_199.gaussianWindow_shifted_fourier_4d"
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
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_199.massiveKernel"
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

/-- Provenance record for `Ai:2024cnp#EQ-100` (`cpconservation.tex` L1121–1124). -/
def eq100_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-100"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_199.not_integrable_invertedWindow_fourier"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1121
    lineEnd := 1124
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-79"]
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#EQ-101` (`cpconservation.tex` L1125–1133). -/
def eq101_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-101"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_199.gaussianSusceptibility_eq_expInt"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 1125
    lineEnd := 1133
    latexLabel := none
  }
  assumptions := ["Ai:2024cnp#ASSUMP-78", "Ai:2024cnp#ASSUMP-79"]
  validityLimits := ["Ai:2024cnp#LIMIT-49"]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Provenance record for `Ai:2024cnp#CLAIM-135` (`cpconservation.tex` L1127–1135). -/
def claim135_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-135"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_199.tendsto_gaussianSusceptibility_large_R"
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
end LeanHEP.Topics.StrongCP.Extensions.T001_199
