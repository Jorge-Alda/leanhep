/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_165
import LeanHEP.Topics.StrongCP.Extensions.T001_61
import LeanHEP.Topics.StrongCP.Extensions.T001_81
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Order.IntermediateValue

/-!
# Large-Volume Limits of Window Observables for General Charge Regulators (T001-182)

Formalizes all four parts of `T001-182` for general nonnegative charge regulators `r : ℤ → [0, ∞)`
in BOTH:
- **Model 1 (2D compact `U(1)` Gaussian/Villain lattice model of `T001_165`):** fixed window
  `1 ≤ P1`, growing exterior `P2 → ∞`, coupling `0 < β`, exponential window observable `expObs c`
  (`c : Fin P1 → ℂ`, with `cSum c`, `cSqSum c`), and
- **Model 2 (Modified Bessel convolution model of `T001_61` / `T001_27`):** `besselI (q - j) x`
  with local sector sequences `u, v : ℤ → ℂ` and growing exterior volume `x → ∞`.

Both normalized expectations `EWindowReg` and `besselExpReg` use Lean totalized complex division
(`a / 0 = 0`). The ratio limits either prove that the leading denominator is nonzero
or assume it explicitly (for example, `regGen r γ ≠ 0` or `localGen v t ≠ 0`).
The two-point regulator gives exact denominator zeros at `π / 2` in the witnesses below.
A second lattice example has an eventually nonzero denominator and a ratio whose norm tends
to infinity. In the Bessel example, `x * den / I₀(x) → 0`. For each bound `B`, eventually
either `den = 0` or `B ≤ ‖besselExpReg‖`.

### Summary of Formalized Parts
- **Part (1) — Fixed summable regulator `r ≥ 0` in the large-volume limit:**
  - Away from zeros (`regGen r γ ≠ 0`, with `Summable r` and in Model 2 `Summable (‖u j‖)`,
    `Summable (‖v j‖)`, `localMom v 0 ≠ 0`): `EWindowReg → windowOpenExp P1 β 0 (expObs c)` and
    `besselExpReg → localMom u 0 / localMom v 0`.
  - At a zero (`regGen r γ = 0`) with `Summable (fun q => r q * q^2)`,
    Model 1 requires `regMom r γ 2 ≠ 0` and shifts by `1 - S * regMom r γ 1 / (π β * regMom r γ 2)` (and recovers
    `windowOpenExp P1 β 0 (expObs c)` when `regMom r γ 1 = 0`); Model 2 with absolutely summable `u, v` shifts to
    `(-M₂ U₀ + 2 M₁ U₁) / (-M₂ V₀ + 2 M₁ V₁)` (requiring `Summable (‖u j‖ * j^2)`,
    `Summable (‖v j‖ * j^2)`, and nonzero corrected denominator).
  - Failure-locus witnesses (`witness1A_lattice_exact_zero_den`, `witness1B_lattice_O_P2_blowup`,
    `witness2A_bessel_exact_zero_den`, `witness2B_bessel_O_x_cancellation_blowup`).
- **Part (2) — Exact zero sets & positivity characterizations of `regGen r`:**
  - Closed forms, positivity, and exact zero-set/order classifications for `geomReg lam`
    (`0 ≤ lam < 1`), `gaussReg σ` (`0 < σ`), `triReg N` (`1 ≤ N`, Fejér kernel, order-2 zeros at
    `2 π k / N` with `¬ (N : ℤ) ∣ k`), and `sharpReg N` (Dirichlet kernel, simple order-1 zeros at
    `2 π k / (2 N + 1)` with `¬ ((2 N + 1 : ℕ) : ℤ) ∣ k`).
  - Structural theorems for nonnegative summable `r`: `regGen_real_iff_even`, Bochner/Herglotz
    `regGen_nonneg_iff_posDef`, `regGen_pos_iff_uniform_pos`, strict diagonal dominance
    `regGen_ne_zero_of_diag_dom` (with asymmetric and non-necessity witnesses), convolution-square
    `regGen_convSq`, Pólya's even-convex criterion `polya_even_convex_regGen_nonneg`,
    `even_nonneg_regGen_zero_implies_mom1_zero`, and `simple_zero_implies_sign_change`.
- **Part (3) — Iterated large-volume-first then regulator-removal limits:**
  - `geomReg lam` (`lam → 1⁻`), `gaussReg σ` (`σ → ∞`), and `triReg N` (`N → ∞`) converge at EVERY
    `γ : ℝ` to the `γ`-independent limit in both models (in Model 2 requiring `Summable (‖u j‖)`,
    `Summable (‖v j‖)`, `localMom v 0 ≠ 0`, and additionally `Summable (‖u j‖ * j^2)`,
    `Summable (‖v j‖ * j^2)` for `triReg`).
  - `sharpReg N` (`N → ∞`) converges away from odd-denominator rationals of `2π` (in Model 2
    requiring `Summable (‖u j‖)`, `Summable (‖v j‖)`, `localMom v 0 ≠ 0`) and oscillates
    at every odd-denominator rational `γ = 2π k / (2m + 1)` (`1 ≤ m`, `¬ (2m + 1) ∣ k`) in both
    models (for `cSum c ≠ 0` in Model 1, and `Summable (‖u j‖)`, `Summable (‖v j‖)`, finite 2nd
    moments of `u, v`, `localMom v 0 ≠ 0`, `localMom v 0 + 2 i tan(γ / 2) localMom v 1 ≠ 0`, and
    `localMom u 1 * localMom v 0 ≠ localMom u 0 * localMom v 1` in Model 2).
  - Asymmetric sharp windows at `γ = π`: `oneSidedSharp N` converges to the `γ = 0` open-window
    limit in Model 1, while `asymSharp N` (`-N ≤ q ≤ N + 1`) converges to a shifted `S`-dependent
    (Model 1) / `U₁, V₁`-dependent (Model 2, requiring finite 2nd moments and
    `2 * localMom v 1 - localMom v 0 ≠ 0`) limit.
- **Part (4) — Joint scaling of positive Gaussian width `σ > 0` with volume (`σ² / P2 → α` or `σ² / x → α`):**
  - **Model 1:** exact finite-`M` dual Poisson identity `EWindowReg_gauss_eq_dual` for `1 ≤ P2`; subcritical
    `α = 0` (`∀ γ`); non-cut `wrap γ < π` for `0 < α < ∞` (effective angle `kappaEff α β * wrap γ`)
    and `α = +∞` (effective angle `wrap γ`); branch cut `γ = (2k + 1) π` for `0 < α < ∞` and
    `α = +∞` (`exp(T/(2β)) * cos(κ S / (2β))`, plus zero-numerator witness at `γ = π`).
  - **Model 2 (`Summable (‖u j‖)`, `Summable (‖v j‖)`):** subcritical `α = 0` via the periodic
    integral `besselNumReg_eq_integral` (`∀ γ`, `localMom v 0 ≠ 0`); for `0 < α ≤ ∞`, exact
    unwrapped integral identity `besselNumReg_gauss_eq_unwrapped_integral`: supercritical `α = +∞`
    (`∀ γ`, `localGen v γ ≠ 0`); non-cut `wrap γ < π`, `0 < α < ∞` (unique root `t_* ∈ (-π, π)` of
    `sin t_* = α(wrap γ - t_*)`, with the ratio limit requiring `localGen v t_* ≠ 0`, and for `γ ∈ (0, π)` strict
    comparison `(α/(1+α)) γ < t_*` and endpoint limits `α → 0⁺, +∞`); branch cut
    `γ = (2k + 1) π`. In coordinates centred on the reduced angle `π`, for `α ≥ 1` the unique saddle is `π` and the ratio limit requires
    `localGen v π ≠ 0`. For `0 < α < 1` the two saddles are `t_+ ∈ (0, π)` and
    `2π - t_+`, with `sin t_+ = α(π - t_+)`. The ratio limit requires
    `localGen v t_+ + localGen v (-t_+) ≠ 0`. The two saddles meet at `π` as `α → 1⁻`.
    At `α = 2 / π`, the leading sum in the denominator vanishes for `v = δ₁`.
  - **Branch-cut exponent (F001-182).** Let `M(α)` be the global maximum of
    `cos t - (α/2)(t-π)²` for `α > 0`. Its derivative is continuous at `1` and
    `M′(1) = 0`. The left and right slopes of `M′` at `1` are `3` and `0`,
    respectively. Hence `M` has no second derivative there.

No claim is made about four-dimensional Yang–Mills or QCD; all results are proved for the two
explicit models above.

T001-182 signed by @Jorge-Alda | model: gemini-4-neon | effort: xhigh.
F001-182 signed by @arossia94 | model: gpt-6.2-astra | effort: ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_182

noncomputable section

open Complex Real MeasureTheory Filter Topology Set Finset
open LeanHEP.Topics.StrongCP.Extensions.T001_164
open LeanHEP.Topics.StrongCP.Extensions.T001_165
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.BesselKernel

/-! ## Section 1: Regulated Expectation Definitions & Analytic Domination Lemmas -/

/-- Trigonometric generating function `R(γ) = ∑'_{q : ℤ} r(q) exp(i γ q)` of a charge weight `r`. -/
def regGen (r : ℤ → ℝ) (γ : ℝ) : ℂ :=
  ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))

/-- `m`-th trigonometric moment `M_m(r, γ) = ∑'_{q : ℤ} r(q) q^m exp(i γ q)` of a charge weight `r`. -/
def regMom (r : ℤ → ℝ) (γ : ℝ) (m : ℕ) : ℂ :=
  ∑' q : ℤ, (r q : ℂ) * (q : ℂ) ^ m * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))

/-- The zeroth moment `regMom r γ 0` coincides with `regGen r γ`. -/
lemma regMom_zero (r : ℤ → ℝ) (γ : ℝ) : regMom r γ 0 = regGen r γ := by
  unfold regMom regGen
  refine tsum_congr fun q => by simp

/-- Regulated sector-summed window numerator in the lattice model of `T001_165`. -/
def ZWindowReg (P1 P2 : ℕ) (β γ : ℝ) (r : ℤ → ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
    windowSectorInt P1 P2 β q F

/-- Regulated normalized window expectation in the lattice model of `T001_165`
(uses Lean totalized division `a / 0 = 0`). -/
def EWindowReg (P1 P2 : ℕ) (β γ : ℝ) (r : ℤ → ℝ) (F : (Fin P1 → ℝ) → ℂ) : ℂ :=
  ZWindowReg P1 P2 β γ r F / ZWindowReg P1 P2 β γ r (fun _ => 1)

/-- Regulated sector-summed numerator in the Bessel convolution model of `T001_61`:
`∑'_{q : ℤ} r(q) exp(i γ q) ∑'_{j : ℤ} u(j) I_{q - j}(x)`. -/
def besselNumReg (x γ : ℝ) (r : ℤ → ℝ) (u : ℤ → ℂ) : ℂ :=
  ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
    (∑' j : ℤ, u j * (besselI (q - j) x : ℂ))

/-- Regulated normalized expectation in the Bessel convolution model of `T001_61`
(uses Lean totalized division `a / 0 = 0`). -/
def besselExpReg (x γ : ℝ) (r : ℤ → ℝ) (u v : ℤ → ℂ) : ℂ :=
  besselNumReg x γ r u / besselNumReg x γ r v

/-- The `2π`-periodic generating function of a local sector sequence.
It is continuous when `u` is absolutely summable (`continuous_localGen`). -/
def localGen (u : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑' j : ℤ, u j * Complex.exp (Complex.I * (j : ℂ) * (t : ℂ))

/-- `m`-th moment `U_m = ∑'_{j : ℤ} u(j) j^m` of a local sector sequence `u : ℤ → ℂ`. -/
def localMom (u : ℤ → ℂ) (m : ℕ) : ℂ :=
  ∑' j : ℤ, u j * (j : ℂ) ^ m

/-- `localGen u 0` equals `localMom u 0`. -/
lemma localGen_zero (u : ℤ → ℂ) : localGen u 0 = localMom u 0 := by
  unfold localGen localMom
  refine tsum_congr fun j => by simp

/-- Sharp symmetric cutoff weight `1_{|q| ≤ N}`. -/
def sharpReg (N : ℕ) (q : ℤ) : ℝ :=
  if |q| ≤ (N : ℤ) then 1 else 0

/-- `ZWindowReg` with `sharpReg N` coincides identically with `T001_165.ZWindowTrunc`. -/
lemma ZWindowReg_sharp_eq_ZWindowTrunc (P1 P2 N : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) :
    ZWindowReg P1 P2 β γ (sharpReg N) F = ZWindowTrunc P1 P2 N β γ F := by
  unfold ZWindowReg ZWindowTrunc
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have habs : |q| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hq)
    simp [sharpReg, habs]
  · intro q hq
    have hnot : ¬ |q| ≤ (N : ℤ) := fun h => hq (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [sharpReg, hnot]

/-- `EWindowReg` with `sharpReg N` coincides identically with `T001_165.EWindowTrunc`. -/
lemma EWindowReg_sharp_eq_EWindowTrunc (P1 P2 N : ℕ) (β γ : ℝ) (F : (Fin P1 → ℝ) → ℂ) :
    EWindowReg P1 P2 β γ (sharpReg N) F = EWindowTrunc P1 P2 N β γ F := by
  unfold EWindowReg EWindowTrunc
  rw [ZWindowReg_sharp_eq_ZWindowTrunc, ZWindowReg_sharp_eq_ZWindowTrunc]

/-! ### Elementary Complex Exponential & Completing-the-Square Bounds (Model 1) -/

/-- Unit modulus `‖exp(i * x)‖ = 1` for every real `x`. -/
lemma norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

/-- Elementary FTC bound: for every `z : ℂ`, `‖exp z - 1‖ ≤ ‖z‖ * exp (max z.re 0)`. -/
lemma norm_exp_sub_one_le_mul_exp_max (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp (max z.re 0) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z))
      (z * Complex.exp ((t : ℂ) * z)) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    simpa [mul_comm] using hlin.cexp
  have hint : IntervalIntegrable (fun s : ℝ => z * Complex.exp ((s : ℂ) * z)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖z‖ * Real.exp (max z.re 0)) (f := fun s : ℝ => z * Complex.exp ((s : ℂ) * z))
    (fun s hs => by
      rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hs
      rw [norm_mul, Complex.norm_exp]
      have hre : ((s : ℂ) * z).re ≤ max z.re 0 := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        by_cases hz : 0 ≤ z.re
        · exact le_trans (mul_le_of_le_one_left hz hs.2) (le_max_left _ _)
        · push Not at hz
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos hs.1.le hz.le) (le_max_right _ _)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (norm_nonneg z))
  simpa using hbd

/-- Second-order FTC Taylor bound: for every `z : ℂ`,
`‖exp z - 1 - z‖ ≤ (‖z‖ ^ 2 / 2) * exp (max z.re 0)`. -/
lemma norm_exp_sub_one_sub_le_sq_mul_exp_max (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ (‖z‖ ^ 2 / 2) * Real.exp (max z.re 0) := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * z) - 1 - (s : ℂ) * z)
      (z * (Complex.exp ((t : ℂ) * z) - 1)) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    have h := (hlin.cexp.sub_const (1 : ℂ)).sub hlin
    convert h using 1; ring
  have hint : IntervalIntegrable (fun s : ℝ => z * (Complex.exp ((s : ℂ) * z) - 1)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) hint
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_self, sub_zero] at hftc
  rw [← hftc]
  have hle : ‖∫ s in (0 : ℝ)..1, z * (Complex.exp ((s : ℂ) * z) - 1)‖ ≤
      ∫ s in (0 : ℝ)..1, (‖z‖ ^ 2 * Real.exp (max z.re 0)) * s := by
    refine intervalIntegral.norm_integral_le_of_norm_le (zero_le_one' ℝ) ?_
      ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
    filter_upwards with s hs
    rw [norm_mul]
    have hsub := norm_exp_sub_one_le_mul_exp_max ((s : ℂ) * z)
    have hre : max ((s : ℂ) * z).re 0 ≤ max z.re 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      apply max_le _ (le_max_right _ _)
      by_cases hz : 0 ≤ z.re
      · exact le_trans (mul_le_of_le_one_left hz hs.2) (le_max_left _ _)
      · push Not at hz
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos hs.1.le hz.le) (le_max_right _ _)
    have hnorm : ‖(s : ℂ) * z‖ = s * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    calc ‖z‖ * ‖Complex.exp ((s : ℂ) * z) - 1‖
        ≤ ‖z‖ * (‖(s : ℂ) * z‖ * Real.exp (max ((s : ℂ) * z).re 0)) :=
          mul_le_mul_of_nonneg_left hsub (norm_nonneg z)
      _ ≤ ‖z‖ * (s * ‖z‖ * Real.exp (max z.re 0)) := by
          rw [hnorm]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre) (mul_nonneg hs.1.le (norm_nonneg z)))
            (norm_nonneg z)
      _ = ‖z‖ ^ 2 * Real.exp (max z.re 0) * s := by ring
  have hint_s : ∫ s in (0 : ℝ)..1, (‖z‖ ^ 2 * Real.exp (max z.re 0)) * s =
      (‖z‖ ^ 2 / 2) * Real.exp (max z.re 0) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  linarith

/-- Model 1 exponent `z_M(q) = (-2 π² β q² + 2 π S q) / M`. -/
def latExpArg (M : ℕ) (β : ℝ) (S : ℂ) (q : ℤ) : ℂ :=
  ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / (M : ℂ) +
    (2 * (Real.pi : ℂ) * S * (q : ℂ)) / (M : ℂ)

/-- Completing-the-square real-part upper bound for `latExpArg M β S q` (`1 ≤ M, 0 < β`):
`(latExpArg M β S q).re ≤ S.re ^ 2 / (2 β M)`, showing NO exponential decay of `r` is ever needed
even when `S.re ≠ 0`. -/
lemma latExpArg_re_le {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (S : ℂ) (q : ℤ) :
    (latExpArg M β S q).re ≤ S.re ^ 2 / (2 * β * (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hre : (latExpArg M β S q).re =
      (-(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 + 2 * Real.pi * S.re * (q : ℝ)) / (M : ℝ) := by
    unfold latExpArg
    have hq2 : ((q : ℂ) ^ 2) = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hq2, Complex.add_re,
      show (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (((q : ℝ) ^ 2 : ℝ) : ℂ) / (M : ℂ)) =
        ((((-(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / (M : ℝ)) : ℝ) : ℂ)) by push_cast; rfl,
      Complex.ofReal_re,
      show (2 * (Real.pi : ℂ) * S * (q : ℂ) / (M : ℂ)) =
        (((2 * Real.pi * (q : ℝ) / (M : ℝ)) : ℝ) : ℂ) * S by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  rw [hre]
  have hsq : 0 ≤ (2 * Real.pi * β * (q : ℝ) - S.re) ^ 2 := sq_nonneg _
  have hnum : -(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 + 2 * Real.pi * S.re * (q : ℝ) ≤
      S.re ^ 2 / (2 * β) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * β)]
    nlinarith [hsq]
  calc (-(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 + 2 * Real.pi * S.re * (q : ℝ)) / (M : ℝ)
      ≤ (S.re ^ 2 / (2 * β)) / (M : ℝ) := div_le_div_of_nonneg_right hnum hMpos.le
    _ = S.re ^ 2 / (2 * β * (M : ℝ)) := by rw [div_div]

/-- Uniform bound on `‖exp (latExpArg M β S q)‖` for `1 ≤ M, 0 < β`. -/
lemma norm_exp_latExpArg_le {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (S : ℂ) (q : ℤ) :
    ‖Complex.exp (latExpArg M β S q)‖ ≤ Real.exp (S.re ^ 2 / (2 * β)) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr (le_trans (latExpArg_re_le hM hβ S q) ?_)
  have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hden : 2 * β ≤ 2 * β * (M : ℝ) := by nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden

/-- Bound uniform in `M` on `‖(M : ℂ) * (exp (latExpArg M β S q) - 1)‖` for `1 ≤ M, 0 < β`. -/
lemma norm_mul_exp_latExpArg_sub_one_le {M : ℕ} (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) (S : ℂ) (q : ℤ) :
    ‖(M : ℂ) * (Complex.exp (latExpArg M β S q) - 1)‖ ≤
      (2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 + 2 * Real.pi * ‖S‖ * |(q : ℝ)|) *
        Real.exp (S.re ^ 2 / (2 * β)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hmax : max (latExpArg M β S q).re 0 ≤ S.re ^ 2 / (2 * β) := by
    refine max_le (le_trans (latExpArg_re_le hM hβ S q) ?_) (by positivity)
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
  have hsub := norm_exp_sub_one_le_mul_exp_max (latExpArg M β S q)
  have hz : ‖(M : ℂ) * latExpArg M β S q‖ ≤
      2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 + 2 * Real.pi * ‖S‖ * |(q : ℝ)| := by
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
    have hmul : (M : ℂ) * latExpArg M β S q =
        ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * S * (q : ℂ) := by
      unfold latExpArg; field_simp [hMC]
    rw [hmul]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2‖ =
        2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs,
        abs_neg, abs_of_pos (by positivity), sq_abs]
    have h2 : ‖2 * (Real.pi : ℂ) * S * (q : ℂ)‖ = 2 * Real.pi * ‖S‖ * |(q : ℝ)| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Complex.norm_intCast, Real.norm_of_nonneg Real.pi_pos.le]
    rw [h1, h2]
  rw [norm_mul]
  calc ‖(M : ℂ)‖ * ‖Complex.exp (latExpArg M β S q) - 1‖
      ≤ ‖(M : ℂ)‖ * (‖latExpArg M β S q‖ * Real.exp (max (latExpArg M β S q).re 0)) :=
        mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
    _ = ‖(M : ℂ) * latExpArg M β S q‖ * Real.exp (max (latExpArg M β S q).re 0) := by
        rw [norm_mul]; ring
    _ ≤ (2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 + 2 * Real.pi * ‖S‖ * |(q : ℝ)|) *
          Real.exp (S.re ^ 2 / (2 * β)) :=
        mul_le_mul hz (Real.exp_le_exp.mpr hmax) (Real.exp_pos _).le (by positivity)

/-- Helper: `z / ((P1 + P2 : ℕ) : ℂ) → 0` as `P2 → ∞`. -/
lemma tendsto_div_add_natCast_complex (z : ℂ) (P1 : ℕ) :
    Tendsto (fun P2 : ℕ => z / ((P1 + P2 : ℕ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
  have hreal : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
  have hC : Tendsto (fun P2 : ℕ => ((((P1 + P2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hreal
    simpa [Function.comp_def] using h
  have hmul : Tendsto (fun P2 : ℕ => z * ((((P1 + P2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa using hC.const_mul z
  refine hmul.congr fun P2 => ?_
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, ← div_eq_mul_inv]

/-- Pointwise limit `(M : ℂ) * (exp (latExpArg M β S q) - 1) → -2 π² β q² + 2 π S q` as `M → ∞`. -/
lemma tendsto_mul_exp_latExpArg_sub_one (β : ℝ) (S : ℂ) (q : ℤ) :
    Tendsto (fun M : ℕ => (M : ℂ) * (Complex.exp (latExpArg M β S q) - 1)) atTop
      (𝓝 (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * S * (q : ℂ))) := by
  let P : ℂ := ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * S * (q : ℂ)
  change Tendsto (fun M : ℕ => (M : ℂ) * (Complex.exp (latExpArg M β S q) - 1)) atTop (𝓝 P)
  have hderiv : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  by_cases hP : P = 0
  · rw [hP]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M).ne'
    have harg : latExpArg M β S q = P / (M : ℂ) := by
      unfold latExpArg; dsimp only [P]; field_simp [hMC]
    rw [harg, hP, zero_div, Complex.exp_zero, sub_self, mul_zero]
  · have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
    have hseq : Tendsto (fun M : ℕ => P / (M : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using tendsto_div_add_natCast_complex P 0
      · filter_upwards [eventually_ge_atTop 1] with M hM
        have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M).ne'
        exact div_ne_zero hP hMC
    have hlim := (hslope.comp hseq).const_mul P
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M).ne'
    have harg : latExpArg M β S q = P / (M : ℂ) := by
      unfold latExpArg; dsimp only [P]; field_simp [hMC]
    dsimp only [Function.comp_def, smul_eq_mul]
    rw [zero_add, Complex.exp_zero, harg]
    field_simp [hP, hMC]

/-- Exact rewriting of `EWindowReg P1 P2 β γ r (expObs c)` (`1 ≤ P1, 1 ≤ P2, 0 < β`) after
canceling the `q`-independent prefactor `(2 π β)^(-(P1+P2-1)/2) / √(P1+P2)`. -/
lemma EWindowReg_expObs_eq {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) (r : ℤ → ℝ) (c : Fin P1 → ℂ) :
    EWindowReg P1 P2 β γ r (expObs c) =
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
        ((∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            Complex.exp (latExpArg (P1 + P2) β (cSum c) q)) /
         (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            Complex.exp (latExpArg (P1 + P2) β 0 q))) := by
  have hPpos : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
  have h2piβ : 0 < 2 * Real.pi * β := by positivity
  let pre : ℂ := (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
      Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)
  have hpre_ne : pre ≠ 0 := by
    dsimp only [pre]
    exact_mod_cast (div_pos (Real.rpow_pos_of_pos h2piβ _) (Real.sqrt_pos.mpr hPpos)).ne'
  let prefC : ℂ := Complex.exp (cSqSum c / (2 * (β : ℂ)) -
      (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
  have hnum : ZWindowReg P1 P2 β γ r (expObs c) =
      pre * (prefC * ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
        Complex.exp (latExpArg (P1 + P2) β (cSum c) q)) := by
    unfold ZWindowReg
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [windowSectorInt_expObs hP1 hP2 hβ q c]
    unfold gVillainPer latExpArg
    dsimp only [pre, prefC]
    rw [Complex.ofReal_mul]
    have hexp : ((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (cSqSum c / (2 * (β : ℂ)) +
          ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) =
        Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
          Complex.exp (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ) +
            2 * (Real.pi : ℂ) * cSum c * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hPC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hPpos.ne'
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast; field_simp [hPC, hβC]; ring
    calc (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (pre * ((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
            Complex.exp (cSqSum c / (2 * (β : ℂ)) +
              ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
              (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))))
        = pre * ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            (((Real.exp (-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2) : ℝ) : ℂ) *
              Complex.exp (cSqSum c / (2 * (β : ℂ)) +
                ((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ) * cSum c -
                (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))))) := by ring
      _ = _ := by rw [hexp]; ring
  have hden : ZWindowReg P1 P2 β γ r (fun _ => 1) =
      pre * ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
        Complex.exp (latExpArg (P1 + P2) β 0 q) := by
    have h1 : (fun _ : Fin P1 → ℝ => (1 : ℂ)) = expObs (fun _ : Fin P1 => (0 : ℂ)) := by
      ext x; unfold expObs; simp
    rw [h1]
    unfold ZWindowReg
    rw [← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [windowSectorInt_expObs hP1 hP2 hβ q (fun _ => 0)]
    have hc0 : cSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSum; simp
    have hc0sq : cSqSum (fun _ : Fin P1 => (0 : ℂ)) = 0 := by unfold cSqSum; simp
    rw [hc0, hc0sq]
    unfold gVillainPer latExpArg
    dsimp only [pre]
    simp only [zero_div, mul_zero, zero_mul, add_zero, Complex.ofReal_mul]
    rw [Complex.ofReal_exp]
    have harg : ((-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2 : ℝ) : ℂ) =
        ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ) := by
      push_cast; ring
    rw [harg]
    simp only [zero_pow two_ne_zero, zero_div, sub_zero, Complex.exp_zero, mul_one]
    ring
  unfold EWindowReg
  rw [hnum, hden, mul_div_mul_left _ _ hpre_ne, mul_div_assoc]

/-! ### Uniform Modified Bessel Ratio Bounds & Integral Representation (Model 2) -/

/-- Evenness of `besselI n x` in the integer order `n : ℤ`. -/
lemma besselI_neg_eq (n : ℤ) (x : ℝ) : besselI (-n) x = besselI n x := by
  unfold besselI
  apply congrArg (· / Real.pi)
  unfold coeff
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold kernel
  push_cast
  rw [show -((n : ℝ)) * t = -((n : ℝ) * t) by ring, Real.cos_neg]

/-- Uniform bound `|besselI n x| ≤ besselI 0 x` for every `n : ℤ` and `x : ℝ`. -/
lemma abs_besselI_le_zero (n : ℤ) (x : ℝ) : |besselI n x| ≤ besselI 0 x := by
  unfold besselI
  rw [abs_div, abs_of_pos Real.pi_pos]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  unfold coeff
  calc |∫ t in (0 : ℝ)..Real.pi, kernel n x t|
      ≤ ∫ t in (0 : ℝ)..Real.pi, |kernel n x t| :=
        intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
    _ ≤ ∫ t in (0 : ℝ)..Real.pi, kernel 0 x t :=
        intervalIntegral.integral_mono_on Real.pi_pos.le
          ((kernel_cont n x).abs.intervalIntegrable 0 Real.pi)
          ((kernel_cont 0 x).intervalIntegrable 0 Real.pi) fun t _ => by
          unfold kernel
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le

/-- Trigonometric induction inequality: `|sin (k u)| ≤ k * |sin u|` for all `k : ℕ, u : ℝ`. -/
lemma abs_sin_nat_mul_le (k : ℕ) (u : ℝ) : |Real.sin ((k : ℝ) * u)| ≤ (k : ℝ) * |Real.sin u| := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((m : ℝ) * u) * Real.cos u + Real.cos ((m : ℝ) * u) * Real.sin u|
        ≤ |Real.sin ((m : ℝ) * u) * Real.cos u| + |Real.cos ((m : ℝ) * u) * Real.sin u| :=
          abs_add_le _ _
      _ = |Real.sin ((m : ℝ) * u)| * |Real.cos u| + |Real.cos ((m : ℝ) * u)| * |Real.sin u| := by
          rw [abs_mul, abs_mul]
      _ ≤ (m : ℝ) * |Real.sin u| * 1 + 1 * |Real.sin u| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ = ((m : ℝ) + 1) * |Real.sin u| := by ring

/-- Trigonometric inequality `1 - cos (n t) ≤ n^2 * (1 - cos t)` for all `n : ℤ, t : ℝ`. -/
lemma one_sub_cos_int_mul_le (n : ℤ) (t : ℝ) :
    1 - Real.cos ((n : ℝ) * t) ≤ (n : ℝ) ^ 2 * (1 - Real.cos t) := by
  have hhalf : ∀ θ : ℝ, 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := fun θ => by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [hhalf ((n : ℝ) * t), hhalf t]
  have hnat : |Real.sin ((n : ℝ) * t / 2)| ≤ |(n : ℝ)| * |Real.sin (t / 2)| := by
    rcases Int.natAbs_eq n with h | h
    · have hn : (n : ℝ) = (n.natAbs : ℝ) := by
        conv_lhs => rw [h]
        exact Int.cast_natCast n.natAbs
      rw [hn, show |(n.natAbs : ℝ)| = (n.natAbs : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
        show (n.natAbs : ℝ) * t / 2 = (n.natAbs : ℝ) * (t / 2) by ring]
      exact abs_sin_nat_mul_le n.natAbs (t / 2)
    · have hn : (n : ℝ) = -(n.natAbs : ℝ) := by
        conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast]
      rw [hn, show |-(n.natAbs : ℝ)| = (n.natAbs : ℝ) by rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _),
        show -(n.natAbs : ℝ) * t / 2 = -((n.natAbs : ℝ) * (t / 2)) by ring, Real.sin_neg, abs_neg]
      exact abs_sin_nat_mul_le n.natAbs (t / 2)
  have hsq : Real.sin ((n : ℝ) * t / 2) ^ 2 ≤ (n : ℝ) ^ 2 * Real.sin (t / 2) ^ 2 := by
    have hnn1 : 0 ≤ |Real.sin ((n : ℝ) * t / 2)| := abs_nonneg _
    have hnn2 : 0 ≤ |(n : ℝ)| * |Real.sin (t / 2)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hmul := mul_le_mul hnat hnat hnn1 hnn2
    nlinarith [sq_abs (Real.sin ((n : ℝ) * t / 2)), sq_abs (n : ℝ), sq_abs (Real.sin (t / 2))]
  linarith

/-- **Elementary uniform-in-`n` modified Bessel ratio bound for ALL `x > 0` and ALL `n : ℤ`:**
`0 ≤ 1 - besselI n x / besselI 0 x ≤ 2 n^2 / x` (hence `|x * (I_n(x)/I_0(x) - 1)| ≤ 2 n^2`,
enabling `O(1/x)` Dominated Convergence for infinite-support regulators with finite 2nd moments). -/
lemma besselI_ratio_sub_one_bound {x : ℝ} (hx : 0 < x) (n : ℤ) :
    0 ≤ 1 - besselI n x / besselI 0 x ∧
    1 - besselI n x / besselI 0 x ≤ 2 * (n : ℝ) ^ 2 / x := by
  have hI0 : 0 < besselI 0 x := besselI_zero_pos x
  have hc0 : 0 < coeff 0 x := coeff_pos x
  constructor
  · rw [sub_nonneg, div_le_one hI0]
    exact (le_abs_self _).trans (abs_besselI_le_zero n x)
  · -- Step 1: `1 - I_n(x)/I_0(x) ≤ n^2 * (1 - I_1(x)/I_0(x))`
    have hstep1 : 1 - besselI n x / besselI 0 x ≤ (n : ℝ) ^ 2 * (1 - besselI 1 x / besselI 0 x) := by
      have hdiv : ∀ m : ℤ, 1 - besselI m x / besselI 0 x = (coeff 0 x - coeff m x) / coeff 0 x := by
        intro m; unfold besselI; field_simp [Real.pi_ne_zero, hc0.ne']
      rw [hdiv n, hdiv 1, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hc0.le
      have hsub : ∀ m : ℤ, coeff 0 x - coeff m x =
          ∫ t in (0 : ℝ)..Real.pi, Real.exp (x * Real.cos t) * (1 - Real.cos ((m : ℝ) * t)) := by
        intro m; unfold coeff
        rw [← intervalIntegral.integral_sub ((kernel_cont 0 x).intervalIntegrable 0 Real.pi)
          ((kernel_cont m x).intervalIntegrable 0 Real.pi)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [kernel, mul_sub]
      rw [hsub n, hsub 1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        fun t _ => ?_
      have htri := one_sub_cos_int_mul_le n t
      have h1 : (n : ℝ) ^ 2 * (Real.exp (x * Real.cos t) * (1 - Real.cos ((1 : ℤ) * t))) =
          Real.exp (x * Real.cos t) * ((n : ℝ) ^ 2 * (1 - Real.cos t)) := by simp; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
    -- Step 2: `1 - I_1(x)/I_0(x) ≤ 1 - I_2(x)/I_0(x) = (2/x) * (I_1(x)/I_0(x)) ≤ 2/x`
    have h2lt1 : besselI 2 x < besselI 1 x := by
      simpa using T001_81.besselI_succ_lt 1 hx
    have hrec : coeff 0 x - coeff 2 x = (2 / x) * coeff 1 x := by
      have h := coeff_recurrence 1 x
      simp only [Int.cast_one, one_mul, show (1 : ℤ) - 1 = 0 by rfl,
        show (1 : ℤ) + 1 = 2 by rfl] at h
      field_simp [hx.ne'] at h ⊢
      linarith
    have hI02 : 1 - besselI 2 x / besselI 0 x = (2 / x) * (besselI 1 x / besselI 0 x) := by
      unfold besselI
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hc0.ne', hx.ne']
      have h' : x * (coeff 0 x - coeff 2 x) = 2 * coeff 1 x := by
        rw [hrec]; field_simp [hx.ne']
      linarith
    have hstep2 : 1 - besselI 1 x / besselI 0 x ≤ 2 / x := by
      have hle1 : 1 - besselI 1 x / besselI 0 x ≤ 1 - besselI 2 x / besselI 0 x := by
        have := div_le_div_of_nonneg_right h2lt1.le hI0.le; linarith
      have hle2 : besselI 1 x / besselI 0 x ≤ 1 :=
        (div_le_one hI0).mpr ((le_abs_self _).trans (abs_besselI_le_zero 1 x))
      calc 1 - besselI 1 x / besselI 0 x
          ≤ (2 / x) * (besselI 1 x / besselI 0 x) := hI02 ▸ hle1
        _ ≤ (2 / x) * 1 := mul_le_mul_of_nonneg_left hle2 (by positivity)
        _ = 2 / x := mul_one _
    calc 1 - besselI n x / besselI 0 x
        ≤ (n : ℝ) ^ 2 * (1 - besselI 1 x / besselI 0 x) := hstep1
      _ ≤ (n : ℝ) ^ 2 * (2 / x) := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
      _ = 2 * (n : ℝ) ^ 2 / x := by ring

/-- Pointwise limit `x * (I_n(x)/I_0(x) - 1) → -n^2 / 2` as `x → ∞`, extracted from
`T001_61.besselKernel.expansion`. -/
lemma tendsto_mul_besselI_ratio_sub_one (n : ℤ) :
    Tendsto (fun x : ℝ => (x : ℂ) * (((besselI n x / besselI 0 x : ℝ) : ℂ) - 1)) atTop
      (𝓝 (-((n : ℂ) ^ 2) / 2)) := by
  have h := besselKernel.expansion.subleading_quad n
  simpa [besselKernel, Complex.ofReal_div] using h

/-- Pointwise limit `I_n(x) / I_0(x) → 1` as `x → ∞`, extracted from `T001_61.besselKernel.expansion`. -/
lemma tendsto_besselI_ratio_one (n : ℤ) :
    Tendsto (fun x : ℝ => ((besselI n x / besselI 0 x : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  have h := besselKernel.expansion.tendsto_one n
  simpa [besselKernel, Complex.ofReal_div] using h

/-- Complex integral representation of `besselI n x` over `[-π, π]`:
`(besselI n x : ℂ) = (1 / (2 π)) * ∫ t in (-π)..π, exp(x cos t) * exp(-i n t)`. -/
lemma besselI_eq_complex_integral (n : ℤ) (x : ℝ) :
    (besselI n x : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-Real.pi)..Real.pi,
          (Real.exp (x * Real.cos t) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) := by
  let f : ℝ → ℂ := fun t => (Real.exp (x * Real.cos t) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
  let g : ℝ → ℂ := fun t => (Real.exp (x * Real.cos t) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -Real.pi) (b := 0) (c := Real.pi)
    (hf_cont.intervalIntegrable (μ := volume) (-Real.pi) 0)
    (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)
  change (besselI n x : ℂ) = (1 / (2 * (Real.pi : ℂ))) * ∫ t in (-Real.pi)..Real.pi, f t
  rw [← hsplit]
  have hneg : (∫ t in (-Real.pi)..0, f t) = ∫ t in (0 : ℝ)..Real.pi, g t := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := Real.pi)
    simp only [neg_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [f, g]
    rw [Real.cos_neg]; push_cast; congr 2; ring
  rw [hneg, ← intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 Real.pi)
    (hf_cont.intervalIntegrable 0 Real.pi)]
  have hcos : ∀ t : ℝ, g t + f t =
      ((2 * (Real.exp (x * Real.cos t) * Real.cos ((n : ℝ) * t)) : ℝ) : ℂ) := by
    intro t
    dsimp only [f, g]
    have h1 : Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) +
        Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ)) =
        2 * (Real.cos ((n : ℝ) * t) : ℂ) := by
      have ha : Complex.I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have hb : -Complex.I * (n : ℂ) * (t : ℂ) = -((((n : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [ha, hb, Complex.ofReal_cos, Complex.cos]
      ring
    calc (Real.exp (x * Real.cos t) : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) +
          (Real.exp (x * Real.cos t) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))
        = (Real.exp (x * Real.cos t) : ℂ) *
            (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) +
              Complex.exp (-Complex.I * (n : ℂ) * (t : ℂ))) := by ring
      _ = (Real.exp (x * Real.cos t) : ℂ) * (2 * (Real.cos ((n : ℝ) * t) : ℂ)) := by rw [h1]
      _ = _ := by push_cast; ring
  simp_rw [hcos, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
  unfold besselI coeff kernel
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp [hpi]

/-- Helper: `Summable (fun j => ‖u j‖)` implies `localGen u` is continuous. -/
lemma continuous_localGen {u : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) :
    Continuous (localGen u) := by
  refine continuous_tsum (fun j => by fun_prop) hu fun j t => ?_
  rw [norm_mul, show Complex.I * (j : ℂ) * (t : ℂ) = Complex.I * (((j : ℝ) * t : ℝ) : ℂ) by
    push_cast; ring, norm_exp_I_mul_real, mul_one]

/-- Helper: `r ≥ 0, Summable r` implies `regGen r` is continuous. -/
lemma continuous_regGen {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) :
    Continuous (regGen r) := by
  refine continuous_tsum (fun q => by fun_prop) hr_sum fun q γ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
    show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_mul_real, mul_one]

/-- Uniform bound `‖localGen u t‖ ≤ ∑' j, ‖u j‖` when `Summable (fun j => ‖u j‖)`. -/
lemma norm_localGen_le {u : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (t : ℝ) :
    ‖localGen u t‖ ≤ ∑' j : ℤ, ‖u j‖ := by
  unfold localGen
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun j => ?_))
  · refine hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    rw [norm_mul, show Complex.I * (j : ℂ) * (t : ℂ) = Complex.I * (((j : ℝ) * t : ℝ) : ℂ) by
      push_cast; ring, norm_exp_I_mul_real, mul_one]
  · rw [norm_mul, show Complex.I * (j : ℂ) * (t : ℂ) = Complex.I * (((j : ℝ) * t : ℝ) : ℂ) by
      push_cast; ring, norm_exp_I_mul_real, mul_one]

/-- Uniform bound `‖regGen r γ‖ ≤ ∑' q, r q` when `r ≥ 0` and `Summable r`. -/
lemma norm_regGen_le {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) (γ : ℝ) :
    ‖regGen r γ‖ ≤ ∑' q : ℤ, r q := by
  unfold regGen
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun q => ?_))
  · refine hr_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
      show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
      show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]

/-- **Exact integral representation of `besselNumReg`:**
for `r ≥ 0` summable and `u` absolutely summable,
`besselNumReg x γ r u = (1 / (2 π)) * ∫ t in (-π)..π, exp(x cos t) * regGen r (γ - t) * localGen u t`. -/
theorem besselNumReg_eq_integral (x γ : ℝ) {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    {u : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) :
    besselNumReg x γ r u =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-Real.pi)..Real.pi,
          (Real.exp (x * Real.cos t) : ℂ) * regGen r (γ - t) * localGen u t := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let I0 := Set.Ioc (-Real.pi) Real.pi
  let μ0 : Measure ℝ := volume.restrict I0
  have hvol_fin : μ0 Set.univ < ⊤ := by
    simp [μ0, I0, Real.volume_Ioc]
  -- Swap `∑'_j` and `∫_{-π}^π` for fixed `q`
  have hinner : ∀ q : ℤ, (∑' j : ℤ, u j * (besselI (q - j) x : ℂ)) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-Real.pi)..Real.pi,
          (Real.exp (x * Real.cos t) : ℂ) * Complex.exp (-Complex.I * (q : ℂ) * (t : ℂ)) *
            localGen u t := by
    intro q
    simp_rw [besselI_eq_complex_integral, ← mul_assoc, mul_comm (u _) (1 / (2 * (Real.pi : ℂ))),
      mul_assoc, tsum_mul_left]
    congr 1
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_of_le hpi_le]
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    have hf1 : ∀ j : ℤ, Integrable (fun t : ℝ => u j * ((Real.exp (x * Real.cos t) : ℂ) *
        Complex.exp (-Complex.I * (((q - j : ℤ) : ℂ) * (t : ℂ))))) μ0 := fun j =>
      (Continuous.integrableOn_Ioc (by fun_prop)).integrable
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hf1
      (by
        have hbd : ∀ j : ℤ, ∫ t, ‖u j * ((Real.exp (x * Real.cos t) : ℂ) *
            Complex.exp (-Complex.I * (((q - j : ℤ) : ℂ) * (t : ℂ))))‖ ∂μ0 ≤
            ‖u j‖ * (Real.exp |x| * (2 * Real.pi)) := fun j => by
          calc ∫ t, ‖u j * ((Real.exp (x * Real.cos t) : ℂ) *
                Complex.exp (-Complex.I * (((q - j : ℤ) : ℂ) * (t : ℂ))))‖ ∂μ0
              ≤ ∫ _t, ‖u j‖ * Real.exp |x| ∂μ0 := by
                refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall fun t => ?_)
                dsimp only
                rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
                  show -Complex.I * (((q - j : ℤ) : ℂ) * (t : ℂ)) =
                    Complex.I * ((-((q - j : ℤ) : ℝ) * t : ℝ) : ℂ) by push_cast; ring,
                  norm_exp_I_mul_real, mul_one]
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
                calc x * Real.cos t ≤ |x * Real.cos t| := le_abs_self _
                  _ = |x| * |Real.cos t| := abs_mul _ _
                  _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
                  _ = |x| := mul_one _
            _ = ‖u j‖ * (Real.exp |x| * (2 * Real.pi)) := by
                rw [MeasureTheory.integral_const, smul_eq_mul]
                have hmeas : μ0.real Set.univ = 2 * Real.pi := by
                  simp only [μ0, I0, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
                  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
                  ring
                rw [hmeas]; ring
        exact (hu.mul_right (Real.exp |x| * (2 * Real.pi))).of_nonneg_of_le
          (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hbd)
    change (∑' j : ℤ, ∫ t, u j * ((Real.exp (x * Real.cos t) : ℂ) *
        Complex.exp (-Complex.I * (((q - j : ℤ) : ℂ) * (t : ℂ)))) ∂μ0) = _
    rw [hswap]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    unfold localGen
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hexp : Complex.exp (-Complex.I * (((q - j : ℤ) : ℂ) * (t : ℂ))) =
        Complex.exp (-Complex.I * ((q : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * (j : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  -- Now swap `∑'_q` and `∫_{-π}^π`
  unfold besselNumReg
  simp_rw [hinner, ← mul_assoc, mul_comm ((r _ : ℂ) * Complex.exp _) (1 / (2 * (Real.pi : ℂ))),
    mul_assoc, tsum_mul_left]
  congr 1
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_of_le hpi_le]
  simp_rw [intervalIntegral.integral_of_le hpi_le]
  have hcont_u : Continuous (localGen u) := continuous_localGen hu
  let Bu : ℝ := ∑' j : ℤ, ‖u j‖
  have hf2 : ∀ q : ℤ, Integrable (fun t : ℝ => (r q : ℂ) * (Complex.exp (Complex.I * ((γ : ℂ) * (q : ℂ))) *
      ((Real.exp (x * Real.cos t) : ℂ) * (Complex.exp (-Complex.I * ((q : ℂ) * (t : ℂ))) *
        localGen u t)))) μ0 := fun q =>
    (Continuous.integrableOn_Ioc (by fun_prop)).integrable
  have hswap2 := MeasureTheory.integral_tsum_of_summable_integral_norm hf2
    (by
      have hbd : ∀ q : ℤ, ∫ t, ‖(r q : ℂ) * (Complex.exp (Complex.I * ((γ : ℂ) * (q : ℂ))) *
          ((Real.exp (x * Real.cos t) : ℂ) * (Complex.exp (-Complex.I * ((q : ℂ) * (t : ℂ))) *
            localGen u t)))‖ ∂μ0 ≤
          r q * (Real.exp |x| * Bu * (2 * Real.pi)) := fun q => by
        calc ∫ t, ‖(r q : ℂ) * (Complex.exp (Complex.I * ((γ : ℂ) * (q : ℂ))) *
              ((Real.exp (x * Real.cos t) : ℂ) * (Complex.exp (-Complex.I * ((q : ℂ) * (t : ℂ))) *
                localGen u t)))‖ ∂μ0
            ≤ ∫ _t, r q * (Real.exp |x| * Bu) ∂μ0 := by
              refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun t => ?_)
              dsimp only
              rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hr_nn q), Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le,
                show Complex.I * ((γ : ℂ) * (q : ℂ)) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by
                  push_cast; ring, norm_exp_I_mul_real, one_mul,
                show -Complex.I * ((q : ℂ) * (t : ℂ)) = Complex.I * ((-(q : ℝ) * t : ℝ) : ℂ) by
                  push_cast; ring, norm_exp_I_mul_real, one_mul]
              refine mul_le_mul_of_nonneg_left ?_ (hr_nn q)
              refine mul_le_mul ?_ (norm_localGen_le hu t) (norm_nonneg _) (Real.exp_pos _).le
              refine Real.exp_le_exp.mpr ?_
              calc x * Real.cos t ≤ |x * Real.cos t| := le_abs_self _
                _ = |x| * |Real.cos t| := abs_mul _ _
                _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
                _ = |x| := mul_one _
          _ = r q * (Real.exp |x| * Bu * (2 * Real.pi)) := by
              rw [MeasureTheory.integral_const, smul_eq_mul]
              have hmeas : μ0.real Set.univ = 2 * Real.pi := by
                simp only [μ0, I0, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
                rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
                ring
              rw [hmeas]; ring
      exact (hr_sum.mul_right (Real.exp |x| * Bu * (2 * Real.pi))).of_nonneg_of_le
        (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hbd)
  change (∑' q : ℤ, ∫ t, (r q : ℂ) * (Complex.exp (Complex.I * ((γ : ℂ) * (q : ℂ))) *
      ((Real.exp (x * Real.cos t) : ℂ) * (Complex.exp (-Complex.I * ((q : ℂ) * (t : ℂ))) *
        localGen u t))) ∂μ0) = _
  rw [hswap2]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  unfold regGen
  rw [← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  have hexp : Complex.exp (Complex.I * ((γ - t : ℝ) : ℂ) * (q : ℂ)) =
      Complex.exp (Complex.I * ((γ : ℂ) * (q : ℂ))) *
        Complex.exp (-Complex.I * ((q : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]; ring

/-! ## Section 2: Part (1) — Fixed Summable Regulator `r ≥ 0` as the Exterior Grows -/

/-- **Model 1 regular limit (`Part 1a`, `regGen r γ ≠ 0`):**
for `1 ≤ P1`, `0 < β`, any nonnegative summable regulator `r : ℤ → [0, ∞)` (no higher moments
and no exponential decay needed, even when `(cSum c).re ≠ 0`), and any angle `γ` with
`regGen r γ ≠ 0`, `EWindowReg P1 P2 β γ r (expObs c) → windowOpenExp P1 β 0 (expObs c) =
exp(cSqSum c / (2 β))` as `P2 → ∞`. -/
theorem part1a_lattice_tendsto {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) (hR : regGen r γ ≠ 0)
    (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ r (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  have hsum_lim : ∀ S : ℂ,
      Tendsto (fun P2 : ℕ => ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β S q)) atTop (𝓝 (regGen r γ)) := by
    intro S
    let bound : ℤ → ℝ := fun q => r q * Real.exp (S.re ^ 2 / (2 * β))
    have hbound : Summable bound := hr_sum.mul_right _
    unfold regGen
    refine tendsto_tsum_of_dominated_convergence hbound (fun q => ?_) ?_
    · -- Pointwise convergence `latExpArg (P1 + P2) β S q → 0`
      have harg0 : Tendsto (fun P2 : ℕ => latExpArg (P1 + P2) β S q) atTop (𝓝 (0 : ℂ)) := by
        unfold latExpArg
        have h1 := tendsto_div_add_natCast_complex (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2) P1
        have h2 := tendsto_div_add_natCast_complex (2 * (Real.pi : ℂ) * S * (q : ℂ)) P1
        simpa using h1.add h2
      have hexp1 : Tendsto (fun P2 : ℕ => Complex.exp (latExpArg (P1 + P2) β S q)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp harg0
      simpa using hexp1.const_mul ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))
    · filter_upwards [eventually_ge_atTop 1] with P2 hP2 q
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_exp_latExpArg_le (by omega) hβ S q) (hr_nn q)
  have hpref : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
    rw [windowOpenExp_expObs P1 hβ 0 c]
    simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero]
    have hsub : Tendsto (fun P2 : ℕ =>
        (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
      (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
    have hsub2 : Tendsto (fun P2 : ℕ =>
        cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
        atTop (𝓝 (cSqSum c / (2 * (β : ℂ)) - 0)) := tendsto_const_nhds.sub hsub
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hsub2
  have hratio : Tendsto (fun P2 : ℕ =>
      (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β (cSum c) q)) /
      (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q))) atTop (𝓝 1) := by
    have h := (hsum_lim (cSum c)).div (hsum_lim 0) hR
    rw [div_self hR] at h
    exact h
  have hmul := hpref.mul hratio
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P2 hP2
  exact (EWindowReg_expObs_eq hP1 hP2 hβ γ r c).symm

/-- **Model 1 vanishing-leading-sum limit (`Part 1b`, `regGen r γ = 0`, finite 2nd moment):**
for `1 ≤ P1`, `0 < β`, nonnegative summable `r` with `Summable (fun q => r q * (q : ℝ) ^ 2)`,
`regGen r γ = 0`, and `regMom r γ 2 ≠ 0`,
`EWindowReg P1 P2 β γ r (expObs c) → windowOpenExp P1 β 0 (expObs c) * (1 - cSum c / (π β) * (regMom r γ 1 / regMom r γ 2))`
as `P2 → ∞`. -/
theorem part1b_lattice_tendsto {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    (hr_m2 : Summable (fun q : ℤ => r q * (q : ℝ) ^ 2))
    (hR0 : regGen r γ = 0) (hM2 : regMom r γ 2 ≠ 0) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ r (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c) *
        (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (regMom r γ 1 / regMom r γ 2)))) := by
  have hr_m1 : Summable (fun q : ℤ => r q * |(q : ℝ)|) := by
    refine (hr_sum.add hr_m2).of_nonneg_of_le (fun q => mul_nonneg (hr_nn q) (abs_nonneg _)) fun q => ?_
    have habs : |(q : ℝ)| ≤ 1 + (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (|(q : ℝ)| - 1), sq_abs (q : ℝ)]
    have hmul := mul_le_mul_of_nonneg_left habs (hr_nn q)
    linarith
  have hsum_scaled : ∀ S : ℂ,
      Tendsto (fun P2 : ℕ =>
        ((P1 + P2 : ℕ) : ℂ) *
          ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            Complex.exp (latExpArg (P1 + P2) β S q)) atTop
      (𝓝 (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom r γ 2 +
        2 * (Real.pi : ℂ) * S * regMom r γ 1)) := by
    intro S
    let bound : ℤ → ℝ := fun q =>
      (2 * Real.pi ^ 2 * β * (r q * (q : ℝ) ^ 2) + 2 * Real.pi * ‖S‖ * (r q * |(q : ℝ)|)) *
        Real.exp (S.re ^ 2 / (2 * β))
    have hbound : Summable bound :=
      ((hr_m2.mul_left (2 * Real.pi ^ 2 * β)).add (hr_m1.mul_left (2 * Real.pi * ‖S‖))).mul_right _
    have hlim_sub : Tendsto (fun P2 : ℕ =>
        ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (((P1 + P2 : ℕ) : ℂ) * (Complex.exp (latExpArg (P1 + P2) β S q) - 1))) atTop
        (𝓝 (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * S * (q : ℂ)))) := by
      refine tendsto_tsum_of_dominated_convergence hbound (fun q => ?_) ?_
      · exact ((tendsto_mul_exp_latExpArg_sub_one β S q).comp
          (tendsto_add_const_left_nat P1)).const_mul
            ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))
      · filter_upwards [eventually_ge_atTop 1] with P2 hP2 q
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
          show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one]
        calc r q * ‖((P1 + P2 : ℕ) : ℂ) * (Complex.exp (latExpArg (P1 + P2) β S q) - 1)‖
            ≤ r q * ((2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 + 2 * Real.pi * ‖S‖ * |(q : ℝ)|) *
                Real.exp (S.re ^ 2 / (2 * β))) :=
              mul_le_mul_of_nonneg_left (norm_mul_exp_latExpArg_sub_one_le (by omega) hβ S q) (hr_nn q)
          _ = bound q := by dsimp only [bound]; ring
    have hlim_eq : (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * S * (q : ℂ))) =
        ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom r γ 2 +
          2 * (Real.pi : ℂ) * S * regMom r γ 1 := by
      have hs2 : Summable (fun q : ℤ => (r q : ℂ) * (q : ℂ) ^ 2 *
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
        refine Summable.of_norm_bounded hr_m2 fun q => ?_
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
          Complex.norm_intCast, sq_abs,
          show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one]
      have hs1 : Summable (fun q : ℤ => (r q : ℂ) * (q : ℂ) ^ 1 *
          Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
        refine Summable.of_norm_bounded hr_m1 fun q => ?_
        rw [pow_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
          Complex.norm_intCast,
          show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one]
      have hrew : ∀ q : ℤ,
          (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * S * (q : ℂ)) =
          ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) *
            ((r q : ℂ) * (q : ℂ) ^ 2 * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) +
          (2 * (Real.pi : ℂ) * S) *
            ((r q : ℂ) * (q : ℂ) ^ 1 * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
        intro q; ring
      rw [tsum_congr hrew, (hs2.mul_left _).tsum_add (hs1.mul_left _),
        tsum_mul_left, tsum_mul_left]
      rfl
    rw [hlim_eq] at hlim_sub
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hsum_e : Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
        Complex.exp (latExpArg (P1 + P2) β S q)) := by
      refine Summable.of_norm_bounded (hr_sum.mul_right (Real.exp (S.re ^ 2 / (2 * β)))) fun q => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_exp_latExpArg_le (by omega) hβ S q) (hr_nn q)
    have hsum_r : Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
      refine Summable.of_norm_bounded hr_sum fun q => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
    have hrew : ∀ q : ℤ,
        (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (((P1 + P2 : ℕ) : ℂ) * (Complex.exp (latExpArg (P1 + P2) β S q) - 1)) =
        ((P1 + P2 : ℕ) : ℂ) *
          ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            Complex.exp (latExpArg (P1 + P2) β S q) -
          (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := fun q => by ring
    rw [tsum_congr hrew, tsum_mul_left, hsum_e.tsum_sub hsum_r]
    change ((P1 + P2 : ℕ) : ℂ) * (_ - regGen r γ) = _
    rw [hR0, sub_zero]
  have hden_ne : ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom r γ 2 ≠ 0 := by
    refine mul_ne_zero ?_ hM2
    exact_mod_cast (neg_ne_zero.mpr (by positivity : (2 * Real.pi ^ 2 * β : ℝ) ≠ 0))
  have hnum := hsum_scaled (cSum c)
  have hden : Tendsto (fun P2 : ℕ =>
      ((P1 + P2 : ℕ) : ℂ) *
        ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q)) atTop
      (𝓝 (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom r γ 2)) := by
    simpa using hsum_scaled 0
  have hratio_lim : Tendsto (fun P2 : ℕ =>
      (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β (cSum c) q)) /
      (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q))) atTop
      (𝓝 (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (regMom r γ 1 / regMom r γ 2))) := by
    have hdiv := hnum.div hden hden_ne
    have hval : (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom r γ 2 +
        2 * (Real.pi : ℂ) * cSum c * regMom r γ 1) /
        (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom r γ 2) =
        1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (regMom r γ 1 / regMom r γ 2) := by
      have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      push_cast; field_simp [hpiC, hβC, hM2]; ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hMC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    dsimp only [Pi.div_apply]
    exact mul_div_mul_left _ _ hMC
  have hpref : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
    rw [windowOpenExp_expObs P1 hβ 0 c]
    simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero]
    have hsub : Tendsto (fun P2 : ℕ =>
        (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
      (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
    have hsub2 : Tendsto (fun P2 : ℕ =>
        cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
        atTop (𝓝 (cSqSum c / (2 * (β : ℂ)) - 0)) := tendsto_const_nhds.sub hsub
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hsub2
  refine (hpref.mul hratio_lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P2 hP2
  exact (EWindowReg_expObs_eq hP1 hP2 hβ γ r c).symm

/-- **Model 1 even-order vanishing corollary (`M_0 = M_1 = 0, M_2 ≠ 0`):**
for `1 ≤ P1`, `0 < β`, nonnegative summable `r` with `Summable (fun q => r q * (q : ℝ) ^ 2)`,
`regGen r γ = 0`, `regMom r γ 1 = 0`, and `regMom r γ 2 ≠ 0`, `EWindowReg` still recovers
`windowOpenExp P1 β 0 (expObs c)`. -/
theorem part1b_lattice_even_order_recovers_zero {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    (hr_m2 : Summable (fun q : ℤ => r q * (q : ℝ) ^ 2))
    (hR0 : regGen r γ = 0) (hM1 : regMom r γ 1 = 0) (hM2 : regMom r γ 2 ≠ 0) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ r (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  have h := part1b_lattice_tendsto hP1 hβ γ hr_nn hr_sum hr_m2 hR0 hM2 c
  simpa [hM1] using h

/-- **Model 2 regular limit (`Part 1a`, `regGen r γ ≠ 0` and `localMom v 0 ≠ 0`):**
for any nonnegative summable `r` and absolutely summable `u, v : ℤ → ℂ` (no higher moments
needed) with `regGen r γ ≠ 0` and `localMom v 0 ≠ 0`,
`besselExpReg x γ r u v → localMom u 0 / localMom v 0` as `x → ∞`. -/
theorem part1a_bessel_tendsto (γ : ℝ) {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hR : regGen r γ ≠ 0) (hV0 : localMom v 0 ≠ 0) :
    Tendsto (fun x : ℝ => besselExpReg x γ r u v) atTop (𝓝 (localMom u 0 / localMom v 0)) := by
  have hnum_lim : ∀ (w : ℤ → ℂ), Summable (fun j => ‖w j‖) →
      Tendsto (fun x : ℝ => besselNumReg x γ r w / (besselI 0 x : ℂ)) atTop
        (𝓝 (regGen r γ * localMom w 0)) := by
    intro w hw
    have hinner : ∀ q : ℤ,
        Tendsto (fun x : ℝ => ∑' j : ℤ, w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ))
          atTop (𝓝 (localMom w 0)) := by
      intro q
      have hmom : localMom w 0 = ∑' j : ℤ, w j * (1 : ℂ) := by
        unfold localMom; refine tsum_congr fun j => by simp
      rw [hmom]
      refine tendsto_tsum_of_dominated_convergence hw
        (fun j => (tendsto_besselI_ratio_one (q - j)).const_mul (w j))
        (Filter.Eventually.of_forall fun x j => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (besselI_zero_pos x)]
          simpa using mul_le_mul_of_nonneg_left
            ((div_le_one (besselI_zero_pos x)).mpr (abs_besselI_le_zero (q - j) x)) (norm_nonneg (w j)))
    let Bw : ℝ := ∑' j : ℤ, ‖w j‖
    have houter : Tendsto (fun x : ℝ =>
        ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (∑' j : ℤ, w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ))) atTop
        (𝓝 (regGen r γ * localMom w 0)) := by
      have hrg : regGen r γ * localMom w 0 =
          ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * localMom w 0 := by
        unfold regGen; rw [← tsum_mul_right]
      rw [hrg]
      refine tendsto_tsum_of_dominated_convergence (hr_sum.mul_right Bw)
        (fun q => (hinner q).const_mul ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))))
        (Filter.Eventually.of_forall fun x q => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
          refine mul_le_mul_of_nonneg_left ?_ (hr_nn q)
          have hnorm : Summable (fun j : ℤ => ‖w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ)‖) := by
            refine hw.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_of_pos (besselI_zero_pos x)]
            simpa using mul_le_mul_of_nonneg_left
              ((div_le_one (besselI_zero_pos x)).mpr (abs_besselI_le_zero (q - j) x)) (norm_nonneg (w j))
          refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun j => ?_) hw)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_pos (besselI_zero_pos x)]
          simpa using mul_le_mul_of_nonneg_left
            ((div_le_one (besselI_zero_pos x)).mpr (abs_besselI_le_zero (q - j) x)) (norm_nonneg (w j)))
    refine houter.congr fun x => ?_
    unfold besselNumReg
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun q => ?_
    have hq : (∑' j : ℤ, w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ)) =
        (∑' j : ℤ, w j * (besselI (q - j) x : ℂ)) * (besselI 0 x : ℂ)⁻¹ := by
      rw [← tsum_mul_right]
      refine tsum_congr fun j => by rw [Complex.ofReal_div, div_eq_mul_inv, mul_assoc]
    rw [hq]; ring
  have hdiv := (hnum_lim u hu).div (hnum_lim v hv) (mul_ne_zero hR hV0)
  rw [mul_div_mul_left _ _ hR] at hdiv
  refine hdiv.congr fun x => ?_
  dsimp only [Pi.div_apply]
  unfold besselExpReg
  have hI0 : (besselI 0 x : ℂ) ≠ 0 := by exact_mod_cast (besselI_zero_pos x).ne'
  rw [div_div_div_cancel_right₀ hI0]

/-- **Model 2 vanishing-leading-sum limit (`Part 1b`, `regGen r γ = 0`, finite 2nd moments):**
for nonnegative summable `r` with `Summable (fun q => r q * (q : ℝ) ^ 2)`, absolutely summable
`u, v : ℤ → ℂ` with finite 2nd moments `Summable (fun j => ‖u j‖ * (j : ℝ) ^ 2)` and
`Summable (fun j => ‖v j‖ * (j : ℝ) ^ 2)`, `regGen r γ = 0`, and
`regMom r γ 1 * localMom v 1 - (1 / 2) * regMom r γ 2 * localMom v 0 ≠ 0`,
`besselExpReg x γ r u v → (M_1 U_1 - (1/2) M_2 U_0) / (M_1 V_1 - (1/2) M_2 V_0)` as `x → ∞`. -/
theorem part1b_bessel_tendsto (γ : ℝ) {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    (hr_m2 : Summable (fun q : ℤ => r q * (q : ℝ) ^ 2))
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖))
    (hu_m2 : Summable (fun j : ℤ => ‖u j‖ * (j : ℝ) ^ 2))
    (hv : Summable (fun j => ‖v j‖))
    (hv_m2 : Summable (fun j : ℤ => ‖v j‖ * (j : ℝ) ^ 2))
    (hR0 : regGen r γ = 0)
    (hD1 : regMom r γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom v 0 ≠ 0) :
    Tendsto (fun x : ℝ => besselExpReg x γ r u v) atTop
      (𝓝 ((regMom r γ 1 * localMom u 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom u 0) /
          (regMom r γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom v 0))) := by
  have hr_m1 : Summable (fun q : ℤ => r q * |(q : ℝ)|) := by
    refine (hr_sum.add hr_m2).of_nonneg_of_le (fun q => mul_nonneg (hr_nn q) (abs_nonneg _)) fun q => ?_
    have habs : |(q : ℝ)| ≤ 1 + (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (|(q : ℝ)| - 1), sq_abs (q : ℝ)]
    linarith [mul_le_mul_of_nonneg_left habs (hr_nn q)]
  have hscaled : ∀ (w : ℤ → ℂ), Summable (fun j => ‖w j‖) →
      Summable (fun j : ℤ => ‖w j‖ * (j : ℝ) ^ 2) →
      Tendsto (fun x : ℝ => (x : ℂ) * (besselNumReg x γ r w / (besselI 0 x : ℂ))) atTop
        (𝓝 (regMom r γ 1 * localMom w 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom w 0)) := by
    intro w hw hw_m2
    have hw_m1 : Summable (fun j : ℤ => ‖w j‖ * |(j : ℝ)|) := by
      refine (hw.add hw_m2).of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (abs_nonneg _)) fun j => ?_
      have habs : |(j : ℝ)| ≤ 1 + (j : ℝ) ^ 2 := by nlinarith [sq_nonneg (|(j : ℝ)| - 1), sq_abs (j : ℝ)]
      linarith [mul_le_mul_of_nonneg_left habs (norm_nonneg (w j))]
    have hinner : ∀ q : ℤ,
        Tendsto (fun x : ℝ =>
          ∑' j : ℤ, w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1))) atTop
          (𝓝 (-(1 / 2 : ℂ) * (q : ℂ) ^ 2 * localMom w 0 + (q : ℂ) * localMom w 1 -
            (1 / 2 : ℂ) * localMom w 2)) := by
      intro q
      let bnd : ℤ → ℝ := fun j => 4 * (q : ℝ) ^ 2 * ‖w j‖ + 4 * (‖w j‖ * (j : ℝ) ^ 2)
      have hbnd : Summable bnd := (hw.mul_left (4 * (q : ℝ) ^ 2)).add (hw_m2.mul_left 4)
      have hlim := tendsto_tsum_of_dominated_convergence hbnd
        (fun j => (tendsto_mul_besselI_ratio_sub_one (q - j)).const_mul (w j))
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx j
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
          have hbd := besselI_ratio_sub_one_bound hx (q - j)
          have hsub : ‖((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1‖ =
              1 - besselI (q - j) x / besselI 0 x := by
            rw [show ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1 =
              (((besselI (q - j) x / besselI 0 x - 1 : ℝ) : ℂ)) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hbd.1])]
            ring
          rw [hsub]
          have hqjsq : (((q - j : ℤ) : ℝ) ^ 2) ≤ 2 * (q : ℝ) ^ 2 + 2 * (j : ℝ) ^ 2 := by
            push_cast; nlinarith [sq_nonneg ((q : ℝ) + (j : ℝ))]
          have hxbd : x * (1 - besselI (q - j) x / besselI 0 x) ≤
              4 * (q : ℝ) ^ 2 + 4 * (j : ℝ) ^ 2 := by
            calc x * (1 - besselI (q - j) x / besselI 0 x)
                ≤ x * (2 * ((q - j : ℤ) : ℝ) ^ 2 / x) := mul_le_mul_of_nonneg_left hbd.2 hx.le
              _ = 2 * ((q - j : ℤ) : ℝ) ^ 2 := by field_simp [hx.ne']
              _ ≤ 4 * (q : ℝ) ^ 2 + 4 * (j : ℝ) ^ 2 := by linarith
          calc ‖w j‖ * (x * (1 - besselI (q - j) x / besselI 0 x))
              ≤ ‖w j‖ * (4 * (q : ℝ) ^ 2 + 4 * (j : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left hxbd (norm_nonneg _)
            _ = bnd j := by dsimp only [bnd]; ring)
      convert hlim using 1
      have hs0 : Summable (fun j : ℤ => w j * (j : ℂ) ^ 0) :=
        Summable.of_norm_bounded hw fun j => by simp
      have hs1 : Summable (fun j : ℤ => w j * (j : ℂ) ^ 1) :=
        Summable.of_norm_bounded hw_m1 fun j => by
          rw [pow_one, norm_mul, Complex.norm_intCast]
      have hs2 : Summable (fun j : ℤ => w j * (j : ℂ) ^ 2) :=
        Summable.of_norm_bounded hw_m2 fun j => by
          rw [norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
      have hrew : ∀ j : ℤ, w j * (-(((q - j : ℤ) : ℂ) ^ 2) / 2) =
          (-(1 / 2 : ℂ) * (q : ℂ) ^ 2) * (w j * (j : ℂ) ^ 0) +
          (q : ℂ) * (w j * (j : ℂ) ^ 1) -
          (1 / 2 : ℂ) * (w j * (j : ℂ) ^ 2) := fun j => by push_cast; ring
      rw [tsum_congr hrew,
        ((hs0.mul_left _).add (hs1.mul_left _)).tsum_sub (hs2.mul_left _),
        (hs0.mul_left _).tsum_add (hs1.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left]
      rfl
    let C0 : ℝ := ∑' j : ℤ, ‖w j‖
    let C2 : ℝ := ∑' j : ℤ, ‖w j‖ * (j : ℝ) ^ 2
    let obnd : ℤ → ℝ := fun q => 4 * C0 * (r q * (q : ℝ) ^ 2) + 4 * C2 * r q
    have hobnd : Summable obnd := (hr_m2.mul_left (4 * C0)).add (hr_sum.mul_left (4 * C2))
    have houter : Tendsto (fun x : ℝ =>
        ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          (∑' j : ℤ, w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1)))) atTop
        (𝓝 (regMom r γ 1 * localMom w 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom w 0)) := by
      have hlim := tendsto_tsum_of_dominated_convergence hobnd
        (fun q => (hinner q).const_mul ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))))
        (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx q
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
          refine le_trans (mul_le_mul_of_nonneg_left (c := 4 * (q : ℝ) ^ 2 * C0 + 4 * C2) ?_ (hr_nn q))
            (le_of_eq (by dsimp only [obnd]; ring))
          let fb : ℤ → ℝ := fun j => 4 * (q : ℝ) ^ 2 * ‖w j‖ + 4 * (‖w j‖ * (j : ℝ) ^ 2)
          have hfb : Summable fb := (hw.mul_left (4 * (q : ℝ) ^ 2)).add (hw_m2.mul_left 4)
          have hpt : ∀ j : ℤ, ‖w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1))‖ ≤
              fb j := fun j => by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le]
            have hbd := besselI_ratio_sub_one_bound hx (q - j)
            have hsub : ‖((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1‖ =
                1 - besselI (q - j) x / besselI 0 x := by
              rw [show ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1 =
                (((besselI (q - j) x / besselI 0 x - 1 : ℝ) : ℂ)) by push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [hbd.1])]
              ring
            rw [hsub]
            have hqjsq : (((q - j : ℤ) : ℝ) ^ 2) ≤ 2 * (q : ℝ) ^ 2 + 2 * (j : ℝ) ^ 2 := by
              push_cast; nlinarith [sq_nonneg ((q : ℝ) + (j : ℝ))]
            have hxbd : x * (1 - besselI (q - j) x / besselI 0 x) ≤
                4 * (q : ℝ) ^ 2 + 4 * (j : ℝ) ^ 2 := by
              calc x * (1 - besselI (q - j) x / besselI 0 x)
                  ≤ x * (2 * ((q - j : ℤ) : ℝ) ^ 2 / x) := mul_le_mul_of_nonneg_left hbd.2 hx.le
                _ = 2 * ((q - j : ℤ) : ℝ) ^ 2 := by field_simp [hx.ne']
                _ ≤ 4 * (q : ℝ) ^ 2 + 4 * (j : ℝ) ^ 2 := by linarith
            calc ‖w j‖ * (x * (1 - besselI (q - j) x / besselI 0 x))
                ≤ ‖w j‖ * (4 * (q : ℝ) ^ 2 + 4 * (j : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left hxbd (norm_nonneg _)
              _ = fb j := by dsimp only [fb]; ring
          have hfn : Summable (fun j : ℤ =>
              ‖w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1))‖) :=
            hfb.of_nonneg_of_le (fun _ => norm_nonneg _) hpt
          calc ‖∑' j : ℤ, w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1))‖
              ≤ ∑' j : ℤ, fb j := (norm_tsum_le_tsum_norm hfn).trans (hfn.tsum_le_tsum hpt hfb)
            _ = 4 * (q : ℝ) ^ 2 * C0 + 4 * C2 := by
                dsimp only [fb, C0, C2]
                rw [(hw.mul_left _).tsum_add (hw_m2.mul_left _), tsum_mul_left, tsum_mul_left])
      have hlim_val : (∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            (-(1 / 2 : ℂ) * (q : ℂ) ^ 2 * localMom w 0 + (q : ℂ) * localMom w 1 -
              (1 / 2 : ℂ) * localMom w 2)) =
          regMom r γ 1 * localMom w 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom w 0 := by
        have hs0 : Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
          refine Summable.of_norm_bounded hr_sum fun q => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
        have hs1 : Summable (fun q : ℤ => (r q : ℂ) * (q : ℂ) ^ 1 *
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
          refine Summable.of_norm_bounded hr_m1 fun q => ?_
          rw [pow_one, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
            Complex.norm_intCast,
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
        have hs2 : Summable (fun q : ℤ => (r q : ℂ) * (q : ℂ) ^ 2 *
            Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
          refine Summable.of_norm_bounded hr_m2 fun q => ?_
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
            Complex.norm_intCast, sq_abs,
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
        have hrew : ∀ q : ℤ,
            (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
              (-(1 / 2 : ℂ) * (q : ℂ) ^ 2 * localMom w 0 + (q : ℂ) * localMom w 1 -
                (1 / 2 : ℂ) * localMom w 2) =
            (-(1 / 2 : ℂ) * localMom w 0) *
              ((r q : ℂ) * (q : ℂ) ^ 2 * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) +
            localMom w 1 *
              ((r q : ℂ) * (q : ℂ) ^ 1 * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) -
            ((1 / 2 : ℂ) * localMom w 2) *
              ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := fun q => by ring
        rw [tsum_congr hrew,
          ((hs2.mul_left _).add (hs1.mul_left _)).tsum_sub (hs0.mul_left _),
          (hs2.mul_left _).tsum_add (hs1.mul_left _),
          tsum_mul_left, tsum_mul_left, tsum_mul_left]
        change -(1 / 2 : ℂ) * localMom w 0 * regMom r γ 2 + localMom w 1 * regMom r γ 1 -
          1 / 2 * localMom w 2 * regGen r γ = _
        rw [hR0]; ring
      rwa [hlim_val] at hlim
    refine houter.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hinner_eq : ∀ q : ℤ,
        (∑' j : ℤ, w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1))) =
        (x : ℂ) * ((∑' j : ℤ, w j * (besselI (q - j) x : ℂ)) / (besselI 0 x : ℂ) - localMom w 0) := by
      intro q
      have hs_rat : Summable (fun j : ℤ => w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ)) := by
        refine Summable.of_norm_bounded hw fun j => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
          abs_of_pos (besselI_zero_pos x)]
        simpa using mul_le_mul_of_nonneg_left
          ((div_le_one (besselI_zero_pos x)).mpr (abs_besselI_le_zero (q - j) x)) (norm_nonneg (w j))
      have hs_w : Summable w := Summable.of_norm hw
      have hrew : ∀ j : ℤ,
          w j * ((x : ℂ) * (((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - 1)) =
          (x : ℂ) * (w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ) - w j) := fun j => by ring
      rw [tsum_congr hrew, tsum_mul_left, hs_rat.tsum_sub hs_w]
      congr 1
      have h1 : (∑' j : ℤ, w j * ((besselI (q - j) x / besselI 0 x : ℝ) : ℂ)) =
          (∑' j : ℤ, w j * (besselI (q - j) x : ℂ)) / (besselI 0 x : ℂ) := by
        rw [div_eq_mul_inv, ← tsum_mul_right]
        refine tsum_congr fun j => by rw [Complex.ofReal_div, mul_assoc, div_eq_mul_inv]
      have h2 : (∑' j : ℤ, w j) = localMom w 0 := by
        unfold localMom; refine tsum_congr fun j => by simp
      rw [h1, h2]
    simp_rw [hinner_eq]
    have hs_num : Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
        ((∑' j : ℤ, w j * (besselI (q - j) x : ℂ)) / (besselI 0 x : ℂ))) := by
      refine Summable.of_norm_bounded (hr_sum.mul_right C0) fun q => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (hr_nn q)
      rw [div_eq_mul_inv, ← tsum_mul_right]
      have hnorm : Summable (fun j : ℤ => ‖w j * (besselI (q - j) x : ℂ) * (besselI 0 x : ℂ)⁻¹‖) := by
        refine hw.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_of_nonneg (besselI_zero_pos x).le, mul_assoc, ← div_eq_mul_inv]
        simpa using mul_le_mul_of_nonneg_left
          ((div_le_one (besselI_zero_pos x)).mpr (abs_besselI_le_zero (q - j) x)) (norm_nonneg (w j))
      refine (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum (fun j => ?_) hw)
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (besselI_zero_pos x).le, mul_assoc, ← div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_left
        ((div_le_one (besselI_zero_pos x)).mpr (abs_besselI_le_zero (q - j) x)) (norm_nonneg (w j))
    have hs_const : Summable (fun q : ℤ =>
        (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * localMom w 0) := by
      refine (Summable.of_norm_bounded hr_sum fun q => ?_).mul_right (localMom w 0)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
    have hrew2 : ∀ q : ℤ,
        (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          ((x : ℂ) * ((∑' j : ℤ, w j * (besselI (q - j) x : ℂ)) / (besselI 0 x : ℂ) - localMom w 0)) =
        (x : ℂ) *
          ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
            ((∑' j : ℤ, w j * (besselI (q - j) x : ℂ)) / (besselI 0 x : ℂ)) -
          (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) * localMom w 0) := fun q => by ring
    rw [tsum_congr hrew2, tsum_mul_left, hs_num.tsum_sub hs_const, tsum_mul_right]
    change (x : ℂ) * (_ - regGen r γ * localMom w 0) = _
    rw [hR0, zero_mul, sub_zero]
    congr 1
    unfold besselNumReg
    rw [div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun q => by rw [div_eq_mul_inv]; ring
  have hdiv := (hscaled u hu hu_m2).div (hscaled v hv hv_m2) hD1
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply]
  unfold besselExpReg
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hI0 : (besselI 0 x : ℂ) ≠ 0 := by exact_mod_cast (besselI_zero_pos x).ne'
  rw [mul_div_mul_left _ _ hxC, div_div_div_cancel_right₀ hI0]

/-- **Model 2 even-order vanishing corollary (`M_0 = M_1 = 0, M_2 ≠ 0, V_0 ≠ 0`):**
for nonnegative summable `r` with finite 2nd moment and `u, v` with finite 2nd moments,
`regGen r γ = 0`, `regMom r γ 1 = 0`, `regMom r γ 2 ≠ 0`, and `localMom v 0 ≠ 0`,
`besselExpReg x γ r u v → localMom u 0 / localMom v 0` even when `localMom u 1 ≠ 0` or `localMom v 1 ≠ 0`. -/
theorem part1b_bessel_even_order_recovers (γ : ℝ) {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : Summable r) (hr_m2 : Summable (fun q : ℤ => r q * (q : ℝ) ^ 2))
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖))
    (hu_m2 : Summable (fun j : ℤ => ‖u j‖ * (j : ℝ) ^ 2))
    (hv : Summable (fun j => ‖v j‖))
    (hv_m2 : Summable (fun j : ℤ => ‖v j‖ * (j : ℝ) ^ 2))
    (hR0 : regGen r γ = 0) (hM1 : regMom r γ 1 = 0) (hM2 : regMom r γ 2 ≠ 0)
    (hV0 : localMom v 0 ≠ 0) :
    Tendsto (fun x : ℝ => besselExpReg x γ r u v) atTop (𝓝 (localMom u 0 / localMom v 0)) := by
  have hD1 : regMom r γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom v 0 ≠ 0 := by
    rw [hM1, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hM2) hV0
  have h := part1b_bessel_tendsto γ hr_nn hr_sum hr_m2 hu hu_m2 hv hv_m2 hR0 hD1
  have hval : (regMom r γ 1 * localMom u 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom u 0) /
      (regMom r γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom r γ 2 * localMom v 0) =
      localMom u 0 / localMom v 0 := by
    rw [hM1]; field_simp [hM2, hV0]; ring
  rwa [hval] at h

/-! ### Part (1b) Failure-Locus & Vanishing-Denominator Witnesses -/

/-- Witness 1A regulator `r(±1) = 1` (zero elsewhere) for exact denominator vanishing at `γ = π/2`. -/
def symTwoPointReg (q : ℤ) : ℝ :=
  if q = 1 ∨ q = -1 then 1 else 0

/-- **Witness 1A (Model 1 exact denominator vanishing for ALL `P1 ≥ 1, P2 ≥ 1, β > 0`):**
for `symTwoPointReg` (`r(±1) = 1`) at `γ = π / 2`, the denominator `ZWindowReg P1 P2 β (π/2)
symTwoPointReg (fun _ => 1)` vanishes. At this angle the totalized quotient is zero
for every numerator. With the constant observable one, the numerator also vanishes. -/
theorem witness1A_lattice_exact_zero_den {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β : ℝ} (hβ : 0 < β) :
    ZWindowReg P1 P2 β (Real.pi / 2) symTwoPointReg (fun _ => 1) = 0 := by
  unfold ZWindowReg
  rw [tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · simp only [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
    have h1 : symTwoPointReg (-1) = 1 ∧ symTwoPointReg 1 = 1 := by unfold symTwoPointReg; norm_num
    rw [h1.1, h1.2]
    have hws : windowSectorInt P1 P2 β (-1) (fun _ => 1) = windowSectorInt P1 P2 β 1 (fun _ => 1) := by
      rw [windowSectorInt_one hP1 hP2 hβ (-1), windowSectorInt_one hP1 hP2 hβ 1]
      unfold gVillainPer; simp
    rw [hws]
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ)) +
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (1 : ℂ)) = 0 := by
      have ha : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        ring
      have hb : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (1 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        ring
      rw [ha, hb, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    push_cast at hexp ⊢
    linear_combination (windowSectorInt P1 P2 β 1 (fun _ => 1)) * hexp
  · intro q hq
    have hnot : ¬ (q = 1 ∨ q = -1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
    simp [symTwoPointReg, hnot]

/-- Witness 1B regulator `r(0) = 6, r(±1) = 1, r(±2) = 4, r(±4) = 1` at `γ = π / 2`:
has `M_0 = 0, M_1 = 2 i ≠ 0, M_2 = 0, M_4 = 384 ≠ 0`. -/
def blowupRegLat (q : ℤ) : ℝ :=
  if q = 0 then 6
  else if |q| = 1 then 1
  else if |q| = 2 then 4
  else if |q| = 4 then 1
  else 0

/-- **Witness 1B (Model 1 `O(P2)` norm blowup with eventually nonzero denominator):**
for `1 ≤ P1`, `0 < β`, and any `c : Fin P1 → ℂ` with `cSum c ≠ 0`, `blowupRegLat` at `γ = π / 2`
has `M_0 = 0, M_1 = 2 i ≠ 0, M_2 = 0, M_4 = 384 ≠ 0`, so the denominator is eventually nonzero
(after canceling the common prefactor, the normalized denominator sum is `O(P2⁻²)` while the
normalized numerator sum is `O(P2⁻¹)`), forcing `∀ B : ℝ, ∀ᶠ P2 in atTop, B ≤ ‖EWindowReg ...‖`. -/
theorem witness1B_lattice_O_P2_blowup {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    {c : Fin P1 → ℂ} (hS : cSum c ≠ 0) :
    regGen blowupRegLat (Real.pi / 2) = 0 ∧
    regMom blowupRegLat (Real.pi / 2) 1 = 2 * Complex.I ∧
    regMom blowupRegLat (Real.pi / 2) 2 = 0 ∧
    regMom blowupRegLat (Real.pi / 2) 4 = 384 ∧
    (∀ᶠ P2 : ℕ in atTop, ZWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (fun _ => 1) ≠ 0) ∧
    (∀ B : ℝ, ∀ᶠ P2 : ℕ in atTop, B ≤ ‖EWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (expObs c)‖) := by
  let S_supp : Finset ℤ := {-4, -2, -1, 0, 1, 2, 4}
  have hzero_off : ∀ q : ℤ, q ∉ S_supp → blowupRegLat q = 0 := by
    intro q hq
    simp only [S_supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    unfold blowupRegLat
    split_ifs with h0 h1 h2 h4
    · omega
    · rw [abs_eq (by decide : (0 : ℤ) ≤ 1)] at h1; omega
    · rw [abs_eq (by decide : (0 : ℤ) ≤ 2)] at h2; omega
    · rw [abs_eq (by decide : (0 : ℤ) ≤ 4)] at h4; omega
    · rfl
  have heI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have he_pow : ∀ q : ℤ, Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) =
      Complex.I ^ q := fun q => by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ) =
      (q : ℂ) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) by ring, Complex.exp_intCast_mul, heI]
  have hIp : (Complex.I : ℂ) ^ (-4 : ℤ) = 1 ∧ (Complex.I : ℂ) ^ (-2 : ℤ) = -1 ∧
      (Complex.I : ℂ) ^ (-1 : ℤ) = -Complex.I ∧ (Complex.I : ℂ) ^ (0 : ℤ) = 1 ∧
      (Complex.I : ℂ) ^ (1 : ℤ) = Complex.I ∧ (Complex.I : ℂ) ^ (2 : ℤ) = -1 ∧
      (Complex.I : ℂ) ^ (4 : ℤ) = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast,
        show (Complex.I : ℂ) ^ 4 = ((Complex.I ^ 2) ^ 2) by ring, Complex.I_sq]; norm_num
    · rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, Complex.I_sq]; norm_num
    · rw [zpow_neg, zpow_one, Complex.inv_I]
    · simp
    · simp
    · rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, Complex.I_sq]
    · rw [show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast,
        show (Complex.I : ℂ) ^ 4 = ((Complex.I ^ 2) ^ 2) by ring, Complex.I_sq]; norm_num
  have hsum7 : ∀ f : ℤ → ℂ, ∑ q ∈ S_supp, f q =
      f (-4) + f (-2) + f (-1) + f 0 + f 1 + f 2 + f 4 := fun f => by
    dsimp only [S_supp]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    ring
  have hbv : blowupRegLat (-4) = 1 ∧ blowupRegLat (-2) = 4 ∧ blowupRegLat (-1) = 1 ∧
      blowupRegLat 0 = 6 ∧ blowupRegLat 1 = 1 ∧ blowupRegLat 2 = 4 ∧ blowupRegLat 4 = 1 := by
    unfold blowupRegLat; norm_num
  have hmom : ∀ m : ℕ, regMom blowupRegLat (Real.pi / 2) m =
      (6 : ℂ) * (0 : ℂ) ^ m +
      ((1 : ℂ) ^ m * Complex.I + (-1 : ℂ) ^ m * (-Complex.I)) +
      (4 : ℂ) * ((2 : ℂ) ^ m * (-1 : ℂ) + (-2 : ℂ) ^ m * (-1 : ℂ)) +
      ((4 : ℂ) ^ m + (-4 : ℂ) ^ m) := by
    intro m
    unfold regMom
    rw [tsum_eq_sum (s := S_supp) (fun q hq => by rw [hzero_off q hq]; simp), hsum7]
    simp_rw [he_pow]
    rw [hbv.1, hbv.2.1, hbv.2.2.1, hbv.2.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.1, hbv.2.2.2.2.2.2,
      hIp.1, hIp.2.1, hIp.2.2.1, hIp.2.2.2.1, hIp.2.2.2.2.1, hIp.2.2.2.2.2.1, hIp.2.2.2.2.2.2]
    push_cast; ring
  have hM0 : regGen blowupRegLat (Real.pi / 2) = 0 := by
    rw [← regMom_zero, hmom 0]; ring
  have hM1 : regMom blowupRegLat (Real.pi / 2) 1 = 2 * Complex.I := by
    rw [hmom 1]; ring
  have hM2 : regMom blowupRegLat (Real.pi / 2) 2 = 0 := by
    rw [hmom 2]; ring
  have hM4 : regMom blowupRegLat (Real.pi / 2) 4 = 384 := by
    rw [hmom 4]; ring
  -- Explicit closed form of numerator and denominator sums over `S_supp`
  have hden_sum : ∀ P2 : ℕ,
      (∑' q : ℤ, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q)) =
        (((6 - 8 * Real.exp (-(8 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) +
          2 * Real.exp (-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) : ℝ) : ℂ)) := by
    intro P2
    rw [tsum_eq_sum (s := S_supp) (fun q hq => by rw [hzero_off q hq]; simp), hsum7]
    simp_rw [he_pow]
    rw [hbv.1, hbv.2.1, hbv.2.2.1, hbv.2.2.2.1, hbv.2.2.2.2.1, hbv.2.2.2.2.2.1, hbv.2.2.2.2.2.2,
      hIp.1, hIp.2.1, hIp.2.2.1, hIp.2.2.2.1, hIp.2.2.2.2.1, hIp.2.2.2.2.2.1, hIp.2.2.2.2.2.2]
    unfold latExpArg
    simp only [Int.cast_neg, Int.cast_ofNat, Int.cast_one, Int.cast_zero, mul_zero, zero_mul,
      zero_div, add_zero, zero_pow two_ne_zero, Complex.exp_zero, neg_sq]
    have ha : ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (4 : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ) =
        ((-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    have hb : ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (2 : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ) =
        ((-(8 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [ha, hb, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast; ring
  -- Note `6 - 8 e^{-u} + 2 e^{-4 u} = 2 (1 - e^{-u})^2 (3 + 2 e^{-u} + e^{-2 u}) > 0` for `u > 0`!
  have hden_pos : ∀ P2 : ℕ, 1 ≤ P2 →
      0 < 6 - 8 * Real.exp (-(8 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) +
        2 * Real.exp (-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) := by
    intro P2 hP2
    let u : ℝ := 8 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)
    have hu : 0 < u := by
      have : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
      positivity
    let t : ℝ := Real.exp (-u)
    have ht0 : 0 < t := Real.exp_pos _
    have ht1 : t < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
    have ht4 : Real.exp (-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) = t ^ 4 := by
      dsimp only [t, u]; rw [← Real.exp_natCast_mul]; congr 1; ring
    change 0 < 6 - 8 * t + 2 * Real.exp (-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)))
    rw [ht4]
    have hfac : 6 - 8 * t + 2 * t ^ 4 = 2 * (1 - t) ^ 2 * (3 + 2 * t + t ^ 2) := by ring
    rw [hfac]
    have h1 : 0 < (1 - t) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < 3 + 2 * t + t ^ 2 := by nlinarith
    positivity
  -- Also `M^2 * (6 - 8 e^{-u} + 2 e^{-4u}) → 2 * (8 π^2 β)^2 * 6 = 768 π^4 β^2`
  have hden_scaled : Tendsto (fun P2 : ℕ =>
      ((P1 + P2 : ℕ) : ℂ) ^ 2 *
        (∑' q : ℤ, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q))) atTop
      (𝓝 ((768 * Real.pi ^ 4 * β ^ 2 : ℝ) : ℂ)) := by
    have hreal : Tendsto (fun P2 : ℕ =>
        ((P1 + P2 : ℕ) : ℝ) ^ 2 *
          (6 - 8 * Real.exp (-(8 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) +
            2 * Real.exp (-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))))) atTop
        (𝓝 (768 * Real.pi ^ 4 * β ^ 2)) := by
      -- Factor `2 * (M * (1 - e^{-c/M}))^2 * (3 + 2 e^{-c/M} + e^{-2c/M})` where `c = 8 π^2 β`!
      let c0 : ℝ := 8 * Real.pi ^ 2 * β
      have hc0 : 0 < c0 := by positivity
      have hM_atTop : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1)
      have h1 : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) * (1 - Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ)))))
          atTop (𝓝 c0) := by
        have hd : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) 1 0 := by
          have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
          simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h
        have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
        have hseq : Tendsto (fun P2 : ℕ => c0 / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨tendsto_const_nhds.div_atTop hM_atTop, ?_⟩
          filter_upwards [eventually_ge_atTop 1] with P2 hP2
          have : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
          exact div_ne_zero hc0.ne' this.ne'
        have hl := (hslope.comp hseq).const_mul c0
        rw [mul_one] at hl
        refine hl.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with P2 hP2
        have hM : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
        dsimp only [Function.comp_def, smul_eq_mul]
        rw [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero]
        field_simp [hc0.ne', hM]
      have h2 : Tendsto (fun P2 : ℕ =>
          3 + 2 * Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ))) +
            (Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ)))) ^ 2) atTop (𝓝 6) := by
        have he : Tendsto (fun P2 : ℕ => Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ)))) atTop (𝓝 1) := by
          have h0 : Tendsto (fun P2 : ℕ => -(c0 / ((P1 + P2 : ℕ) : ℝ))) atTop (𝓝 0) := by
            simpa using (tendsto_const_nhds.div_atTop hM_atTop).neg
          simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h0
        have hl := ((tendsto_const_nhds (x := (3 : ℝ))).add (he.const_mul 2)).add (he.pow 2)
        have h6 : (3 : ℝ) + 2 * 1 + 1 ^ 2 = 6 := by norm_num
        rwa [h6] at hl
      have hprod := ((h1.pow 2).const_mul 2).mul h2
      have hval : 2 * c0 ^ 2 * 6 = 768 * Real.pi ^ 4 * β ^ 2 := by dsimp only [c0]; ring
      rw [hval] at hprod
      refine hprod.congr fun P2 => ?_
      have ht4 : Real.exp (-(32 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) =
          (Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ)))) ^ 4 := by
        dsimp only [c0]; rw [← Real.exp_natCast_mul]; congr 1; ring
      have ht1 : Real.exp (-(8 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) =
          Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ))) := rfl
      rw [ht4, ht1]
      generalize Real.exp (-(c0 / ((P1 + P2 : ℕ) : ℝ))) = t
      ring
    have hC := (Complex.continuous_ofReal.tendsto _).comp hreal
    refine hC.congr fun P2 => ?_
    dsimp only [Function.comp_def]
    rw [hden_sum P2]; push_cast; rfl
  -- Numerator scaled by `M`: converges to `2 * π * cSum c * (2 i) = 4 π i * cSum c ≠ 0`
  have hnum_scaled : Tendsto (fun P2 : ℕ =>
      ((P1 + P2 : ℕ) : ℂ) *
        (∑' q : ℤ, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β (cSum c) q))) atTop
      (𝓝 (4 * (Real.pi : ℂ) * Complex.I * cSum c)) := by
    have hrew : ∀ P2 : ℕ, 1 ≤ P2 →
        ((P1 + P2 : ℕ) : ℂ) *
          (∑' q : ℤ, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
            Complex.exp (latExpArg (P1 + P2) β (cSum c) q)) =
        ∑ q ∈ S_supp, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          (((P1 + P2 : ℕ) : ℂ) * (Complex.exp (latExpArg (P1 + P2) β (cSum c) q) - 1)) := by
      intro P2 _
      rw [tsum_eq_sum (s := S_supp) (fun q hq => by rw [hzero_off q hq]; simp)]
      have h0 : ∑ q ∈ S_supp, (blowupRegLat q : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) = 0 := by
        rw [← hM0]
        unfold regGen
        exact (tsum_eq_sum (s := S_supp) (fun q hq => by rw [hzero_off q hq]; simp)).symm
      calc ((P1 + P2 : ℕ) : ℂ) * ∑ q ∈ S_supp, (blowupRegLat q : ℂ) *
              Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
              Complex.exp (latExpArg (P1 + P2) β (cSum c) q)
          = ((P1 + P2 : ℕ) : ℂ) * ((∑ q ∈ S_supp, (blowupRegLat q : ℂ) *
              Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
              Complex.exp (latExpArg (P1 + P2) β (cSum c) q)) -
            ∑ q ∈ S_supp, (blowupRegLat q : ℂ) *
              Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ))) := by rw [h0, sub_zero]
        _ = _ := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
    have hsum_lim : Tendsto (fun P2 : ℕ =>
        ∑ q ∈ S_supp, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          (((P1 + P2 : ℕ) : ℂ) * (Complex.exp (latExpArg (P1 + P2) β (cSum c) q) - 1))) atTop
        (𝓝 (∑ q ∈ S_supp, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * cSum c * (q : ℂ)))) := by
      refine tendsto_finset_sum_complex S_supp fun q _ => ?_
      exact ((tendsto_mul_exp_latExpArg_sub_one β (cSum c) q).comp
        (tendsto_add_const_left_nat P1)).const_mul
          ((blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)))
    have hval : (∑ q ∈ S_supp, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * cSum c * (q : ℂ))) =
        4 * (Real.pi : ℂ) * Complex.I * cSum c := by
      have hsplit : (∑ q ∈ S_supp, (blowupRegLat q : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
            (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * cSum c * (q : ℂ))) =
          ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * regMom blowupRegLat (Real.pi / 2) 2 +
            2 * (Real.pi : ℂ) * cSum c * regMom blowupRegLat (Real.pi / 2) 1 := by
        unfold regMom
        rw [tsum_eq_sum (s := S_supp) (fun q hq => by rw [hzero_off q hq]; simp),
          tsum_eq_sum (s := S_supp) (fun q hq => by rw [hzero_off q hq]; simp),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hsplit, hM2, hM1]; ring
    rw [hval] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    exact (hrew P2 hP2).symm
  -- Combine to get `EWindowReg / (P1 + P2) → L ≠ 0`, hence `‖EWindowReg‖ → ∞`
  have hden_ev_ne : ∀ᶠ P2 : ℕ in atTop,
      ZWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (fun _ => 1) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hPpos : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
    have h2piβ : 0 < 2 * Real.pi * β := by positivity
    let pre : ℂ := (((2 * Real.pi * β) ^ (-((((P1 + P2 : ℕ) : ℝ) - 1) / 2)) /
        Real.sqrt ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)
    have hpre_ne : pre ≠ 0 := by
      dsimp only [pre]
      exact_mod_cast (div_pos (Real.rpow_pos_of_pos h2piβ _) (Real.sqrt_pos.mpr hPpos)).ne'
    have heq : ZWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (fun _ => 1) =
        pre * ∑' q : ℤ, (blowupRegLat q : ℂ) *
          Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q) := by
      unfold ZWindowReg
      rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      rw [windowSectorInt_one hP1 hP2 hβ q]
      unfold gVillainPer latExpArg
      dsimp only [pre]
      simp only [zero_mul, mul_zero, zero_div, add_zero, Complex.ofReal_mul, Complex.ofReal_exp]
      have hexp : Complex.exp (((-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) : ℝ) : ℂ) *
            (((q : ℝ) ^ 2 : ℝ) : ℂ)) =
          Complex.exp (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [hexp]; ring
    rw [heq, hden_sum P2]
    exact mul_ne_zero hpre_ne (by exact_mod_cast (hden_pos P2 hP2).ne')
  refine ⟨hM0, hM1, hM2, hM4, hden_ev_ne, ?_⟩
  -- Now prove `∀ B, ∀ᶠ P2, B ≤ ‖EWindowReg‖`
  have hL_ne : Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      (4 * (Real.pi : ℂ) * Complex.I * cSum c / ((768 * Real.pi ^ 4 * β ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero ?_ ?_)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero) hS
    · exact_mod_cast (by positivity : (768 * Real.pi ^ 4 * β ^ 2 : ℝ) ≠ 0)
  have hdiv_M : Tendsto (fun P2 : ℕ =>
      EWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (expObs c) / ((P1 + P2 : ℕ) : ℂ)) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        (4 * (Real.pi : ℂ) * Complex.I * cSum c / ((768 * Real.pi ^ 4 * β ^ 2 : ℝ) : ℂ)))) := by
    have hpref : Tendsto (fun P2 : ℕ =>
        Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
        (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))))) := by
      have hsub : Tendsto (fun P2 : ℕ =>
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
        (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
      simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub hsub)
    have h768_ne : ((768 * Real.pi ^ 4 * β ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (768 * Real.pi ^ 4 * β ^ 2 : ℝ) ≠ 0)
    have hq := hpref.mul (hnum_scaled.div hden_scaled h768_ne)
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    dsimp only [Pi.div_apply]
    rw [EWindowReg_expObs_eq hP1 hP2 hβ (Real.pi / 2) blowupRegLat c]
    have hMC : ((P1 + P2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    have hden_ne : (∑' q : ℤ, (blowupRegLat q : ℂ) *
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (q : ℂ)) *
        Complex.exp (latExpArg (P1 + P2) β 0 q)) ≠ 0 := by
      rw [hden_sum P2]; exact_mod_cast (hden_pos P2 hP2).ne'
    field_simp [hMC, hden_ne]
  intro B
  let L := Complex.exp (cSqSum c / (2 * (β : ℂ))) *
      (4 * (Real.pi : ℂ) * Complex.I * cSum c / ((768 * Real.pi ^ 4 * β ^ 2 : ℝ) : ℂ))
  have hLpos : 0 < ‖L‖ := norm_pos_iff.mpr hL_ne
  have hnorm_lim : Tendsto (fun P2 : ℕ =>
      ‖EWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (expObs c) / ((P1 + P2 : ℕ) : ℂ)‖) atTop
      (𝓝 ‖L‖) := hdiv_M.norm
  have hev1 : ∀ᶠ P2 : ℕ in atTop, ‖L‖ / 2 ≤
      ‖EWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (expObs c) / ((P1 + P2 : ℕ) : ℂ)‖ :=
    hnorm_lim.eventually (Ici_mem_nhds (by linarith))
  have hev2 : ∀ᶠ P2 : ℕ in atTop, B ≤ (‖L‖ / 2) * ((P1 + P2 : ℕ) : ℝ) := by
    have ht : Tendsto (fun P2 : ℕ => (‖L‖ / 2) * ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
    exact ht.eventually_ge_atTop B
  filter_upwards [hev1, hev2, eventually_ge_atTop 1] with P2 h1 h2 hP2
  have hMpos : (0 : ℝ) < (P1 + P2 : ℕ) := by exact_mod_cast (by omega : 0 < P1 + P2)
  rw [norm_div, Complex.norm_natCast] at h1
  have hmul : (‖L‖ / 2) * ((P1 + P2 : ℕ) : ℝ) ≤
      ‖EWindowReg P1 P2 β (Real.pi / 2) blowupRegLat (expObs c)‖ := by
    rwa [le_div_iff₀ hMpos] at h1
  linarith

/-- **Witness 2A (Model 2 exact denominator vanishing for ALL `x : ℝ`):**
for `symTwoPointReg` (`r(±1) = 1`) at `γ = π / 2` and any even `v : ℤ → ℂ` (`∀ j, v (-j) = v j`),
`besselNumReg x (π / 2) symTwoPointReg v = 0` for every real `x`. Hence the totalized
ratio is zero at this angle. If the numerator sequence `u` is even, applying the same
theorem to `u` gives zero for the numerator as well. -/
theorem witness2A_bessel_exact_zero_den (x : ℝ) {v : ℤ → ℂ} (hv_even : ∀ j : ℤ, v (-j) = v j) :
    besselNumReg x (Real.pi / 2) symTwoPointReg v = 0 := by
  unfold besselNumReg
  rw [tsum_eq_sum (s := ({-1, 1} : Finset ℤ))]
  · simp only [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
    have h1 : symTwoPointReg (-1) = 1 ∧ symTwoPointReg 1 = 1 := by unfold symTwoPointReg; norm_num
    rw [h1.1, h1.2]
    have hsum_eq : (∑' j : ℤ, v j * (besselI (-1 - j) x : ℂ)) =
        ∑' j : ℤ, v j * (besselI (1 - j) x : ℂ) := by
      rw [← Equiv.tsum_eq (Equiv.neg ℤ)]
      refine tsum_congr fun j => ?_
      change v (-j) * (besselI (-1 - -j) x : ℂ) = v j * (besselI (1 - j) x : ℂ)
      rw [hv_even j, show (-1 - -j : ℤ) = -(1 - j) by ring, besselI_neg_eq]
    rw [hsum_eq]
    have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ)) +
        Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (1 : ℂ)) = 0 := by
      have ha : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (-1 : ℂ) = -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
        ring
      have hb : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * (1 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        ring
      rw [ha, hb, Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    push_cast at hexp ⊢
    linear_combination (∑' j : ℤ, v j * (besselI (1 - j) x : ℂ)) * hexp
  · intro q hq
    have hnot : ¬ (q = 1 ∨ q = -1) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq; omega
    simp [symTwoPointReg, hnot]

/-- Witness 2B local sequences on `{0, 1}` achieving exact `O(1/x)` denominator cancellation
`2 M_1 V_1 = M_2 V_0` with all four nonzero at `sharpReg 1`, `γ = 2 π / 3`. -/
def blowupBesselV (j : ℤ) : ℂ :=
  if j = 0 then ((2 * Real.sqrt 3 : ℝ) : ℂ) - Complex.I
  else if j = 1 then Complex.I
  else 0

def deltaZero (j : ℤ) : ℂ :=
  if j = 0 then 1 else 0

/-- **Witness 2B (Model 2 `O(1/x)` denominator cancellation with unbounded norm blowup whenever
the denominator is nonzero):**
for `sharpReg 1` at `γ = 2 π / 3`, `u = deltaZero`, `v = blowupBesselV`:
`M_0 = 0`, `M_1 = i √3`, `M_2 = -1`, `V_0 = 2 √3`, `V_1 = i`, so `M_1 V_1 - (1/2) M_2 V_0 = 0`
while `M_1 U_1 - (1/2) M_2 U_0 = 1 / 2 ≠ 0`. Hence `x * (num / I_0) → 1 / 2 ≠ 0`,
`x * (den / I_0) → 0`, and for every `B : ℝ` eventually `den = 0 ∨ B ≤ ‖besselExpReg‖`. -/
theorem witness2B_bessel_O_x_cancellation_blowup :
    let γ : ℝ := 2 * Real.pi / 3
    Tendsto (fun x : ℝ => (x : ℂ) * (besselNumReg x γ (sharpReg 1) deltaZero / (besselI 0 x : ℂ)))
      atTop (𝓝 (1 / 2 : ℂ)) ∧
    Tendsto (fun x : ℝ => (x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ)))
      atTop (𝓝 0) ∧
    (∀ B : ℝ, ∀ᶠ x : ℝ in atTop,
      besselNumReg x γ (sharpReg 1) blowupBesselV = 0 ∨
        B ≤ ‖besselExpReg x γ (sharpReg 1) deltaZero blowupBesselV‖) := by
  intro γ
  have hω : Complex.exp (Complex.I * (γ : ℂ)) = -(1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    dsimp only [γ]
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hω_inv : Complex.exp (Complex.I * (γ : ℂ) * (-1 : ℂ)) =
      -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    dsimp only [γ]
    rw [show Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ) * (-1 : ℂ) =
      -((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      show -((2 * Real.pi / 3 : ℝ) : ℂ) = ((-(2 * Real.pi / 3) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hnum_eq : ∀ x : ℝ,
      (x : ℂ) * (besselNumReg x γ (sharpReg 1) deltaZero / (besselI 0 x : ℂ)) =
        -((x : ℂ) * (((besselI 1 x / besselI 0 x : ℝ) : ℂ) - 1)) := by
    intro x
    have hI0 : (besselI 0 x : ℂ) ≠ 0 := by exact_mod_cast (besselI_zero_pos x).ne'
    unfold besselNumReg
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have hnot : ¬ |q| ≤ (1 : ℤ) := by rw [abs_le]; omega
      simp [sharpReg, hnot])]
    have hd : ∀ q : ℤ, (∑' j : ℤ, deltaZero j * (besselI (q - j) x : ℂ)) = (besselI q x : ℂ) := by
      intro q
      rw [tsum_eq_single (0 : ℤ) (fun j hj => by simp [deltaZero, hj])]
      simp [deltaZero]
    simp_rw [hd]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hsr : sharpReg 1 (-1) = 1 ∧ sharpReg 1 0 = 1 ∧ sharpReg 1 1 = 1 := by
      unfold sharpReg; norm_num
    rw [hsr.1, hsr.2.1, hsr.2.2, besselI_neg_eq]
    push_cast
    simp only [mul_zero, Complex.exp_zero, mul_one, one_mul]
    rw [hω_inv, hω]
    field_simp [hI0]
    ring
  have hden_eq : ∀ x : ℝ,
      (x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ)) =
        -(((2 * Real.sqrt 3 : ℝ) : ℂ) - Complex.I) *
          ((x : ℂ) * (((besselI 1 x / besselI 0 x : ℝ) : ℂ) - 1)) +
        Complex.I * ((-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) *
            ((x : ℂ) * (((besselI 2 x / besselI 0 x : ℝ) : ℂ) - 1)) +
          ((x : ℂ) * (((besselI 1 x / besselI 0 x : ℝ) : ℂ) - 1))) := by
    intro x
    have hI0 : (besselI 0 x : ℂ) ≠ 0 := by exact_mod_cast (besselI_zero_pos x).ne'
    unfold besselNumReg
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have hnot : ¬ |q| ≤ (1 : ℤ) := by rw [abs_le]; omega
      simp [sharpReg, hnot])]
    have hv : ∀ q : ℤ, (∑' j : ℤ, blowupBesselV j * (besselI (q - j) x : ℂ)) =
        (((2 * Real.sqrt 3 : ℝ) : ℂ) - Complex.I) * (besselI q x : ℂ) +
        Complex.I * (besselI (q - 1) x : ℂ) := by
      intro q
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) (fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [blowupBesselV, hj.1, hj.2])]
      simp only [Finset.sum_pair (zero_ne_one : (0 : ℤ) ≠ 1), blowupBesselV, ↓reduceIte,
        one_ne_zero, sub_zero]
    simp_rw [hv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hsr : sharpReg 1 (-1) = 1 ∧ sharpReg 1 0 = 1 ∧ sharpReg 1 1 = 1 := by
      unfold sharpReg; norm_num
    rw [hsr.1, hsr.2.1, hsr.2.2,
      show (-1 - 1 : ℤ) = -2 by rfl, show (0 - 1 : ℤ) = -1 by rfl, show (1 - 1 : ℤ) = 0 by rfl,
      besselI_neg_eq 1, besselI_neg_eq 2]
    push_cast
    simp only [mul_zero, Complex.exp_zero, mul_one, one_mul]
    rw [hω_inv, hω]
    field_simp [hI0]
    ring
  have h1 := tendsto_mul_besselI_ratio_sub_one 1
  have h2 := tendsto_mul_besselI_ratio_sub_one 2
  have hnum_lim : Tendsto (fun x : ℝ =>
      (x : ℂ) * (besselNumReg x γ (sharpReg 1) deltaZero / (besselI 0 x : ℂ))) atTop (𝓝 (1 / 2 : ℂ)) := by
    have h := h1.neg
    have hv : -(-((1 : ℤ) : ℂ) ^ 2 / 2) = (1 / 2 : ℂ) := by norm_num
    rw [hv] at h
    exact h.congr fun x => (hnum_eq x).symm
  have hden_lim : Tendsto (fun x : ℝ =>
      (x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ))) atTop (𝓝 0) := by
    have h := (h1.const_mul (-(((2 * Real.sqrt 3 : ℝ) : ℂ) - Complex.I))).add
      (((h2.const_mul (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I)).add h1).const_mul Complex.I)
    have hval : -(((2 * Real.sqrt 3 : ℝ) : ℂ) - Complex.I) * (-((1 : ℤ) : ℂ) ^ 2 / 2) +
        Complex.I * ((-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) * (-((2 : ℤ) : ℂ) ^ 2 / 2) +
          (-((1 : ℤ) : ℂ) ^ 2 / 2)) = 0 := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hval] at h
    exact h.congr fun x => (hden_eq x).symm
  refine ⟨hnum_lim, hden_lim, ?_⟩
  intro B
  let M : ℝ := max B 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev_num : ∀ᶠ x : ℝ in atTop,
      (1 / 4 : ℝ) ≤ ‖(x : ℂ) * (besselNumReg x γ (sharpReg 1) deltaZero / (besselI 0 x : ℂ))‖ := by
    have hn := hnum_lim.norm
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf] at hn
    exact hn.eventually (Ici_mem_nhds (by norm_num))
  have hev_den : ∀ᶠ x : ℝ in atTop,
      ‖(x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ))‖ ≤ 1 / (4 * M) := by
    have hn := hden_lim.norm
    rw [norm_zero] at hn
    exact hn.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hev_num, hev_den, eventually_gt_atTop (0 : ℝ)] with x hN hD hx
  by_cases h0 : besselNumReg x γ (sharpReg 1) blowupBesselV = 0
  · exact Or.inl h0
  · right
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hI0 : (besselI 0 x : ℂ) ≠ 0 := by exact_mod_cast (besselI_zero_pos x).ne'
    have hD_pos : 0 < ‖(x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ))‖ :=
      norm_pos_iff.mpr (mul_ne_zero hxC (div_ne_zero h0 hI0))
    have hrew : besselExpReg x γ (sharpReg 1) deltaZero blowupBesselV =
        ((x : ℂ) * (besselNumReg x γ (sharpReg 1) deltaZero / (besselI 0 x : ℂ))) /
        ((x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ))) := by
      unfold besselExpReg
      rw [mul_div_mul_left _ _ hxC, div_div_div_cancel_right₀ hI0]
    rw [hrew, norm_div]
    calc B ≤ M := le_max_left _ _
      _ = (1 / 4 : ℝ) / (1 / (4 * M)) := by field_simp [hM.ne']
      _ ≤ ‖(x : ℂ) * (besselNumReg x γ (sharpReg 1) deltaZero / (besselI 0 x : ℂ))‖ /
          ‖(x : ℂ) * (besselNumReg x γ (sharpReg 1) blowupBesselV / (besselI 0 x : ℂ))‖ :=
        div_le_div₀ (by positivity) hN hD_pos hD

/-! ## Section 3: Part (2) — Classification of Non-Vanishing Regulators & Canonical Families -/

/-- Geometric regulator `r_λ(q) = λ ^ |q|` (`0 ≤ λ < 1`). -/
def geomReg (lam : ℝ) (q : ℤ) : ℝ :=
  lam ^ q.natAbs

/-- Gaussian regulator `r_σ(q) = exp(-q² / (2 σ²))` (`0 < σ`). -/
def gaussReg (σ : ℝ) (q : ℤ) : ℝ :=
  Real.exp (-((q : ℝ) ^ 2) / (2 * σ ^ 2))

/-- Triangular / Fejér regulator `r_N(q) = max (0, 1 - |q| / N)` (`1 ≤ N`). -/
def triReg (N : ℕ) (q : ℤ) : ℝ :=
  max 0 (1 - |(q : ℝ)| / (N : ℝ))

/-- Convolution square `(a * ã)(q) = ∑'_{k : ℤ} a(k) a(k + q)` of a nonnegative weight `a`. -/
def convSq (a : ℤ → ℝ) (q : ℤ) : ℝ :=
  ∑' k : ℤ, a k * a (k + q)

/-- Helper: `exp(k * (2 π i)) = 1` for every integer `k : ℤ`. -/
lemma cexp_int_mul_two_pi_I (k : ℤ) :
    Complex.exp ((k : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  rw [Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- Helper: `intervalIntegral` distributes over a finite sum of continuous functions. -/
lemma intervalIntegral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (a b : ℝ) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  have hsum_cont : ∀ t : Finset ι, (∀ i ∈ t, Continuous (f i)) → Continuous (fun x => ∑ i ∈ t, f i x) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp [continuous_const]
    | @insert x s hx ih =>
      intro h
      have hx' : Continuous (f x) := h x (Finset.mem_insert_self x s)
      have hs' : Continuous (fun y => ∑ i ∈ s, f i y) := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert hx] using hx'.fun_add hs'
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add
      ((hf x (Finset.mem_insert_self x s)).intervalIntegrable a b)
      ((hsum_cont s fun i hi => hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Helper: splitting a summable `ℤ → ℂ` series into `q = 0`, positive `n + 1`, and negative `-(n + 1)`. -/
lemma tsum_int_split_complex {f : ℤ → ℂ} (hf : Summable f) :
    (∑' q : ℤ, f q) = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + (∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ))) := by
  have h1 : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (fun _ _ h => Int.ofNat.inj h)
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.comp_injective (fun a b h => by omega)
  have hsplit := tsum_of_nat_of_neg_add_one h1 h2
  rw [hsplit, h1.tsum_eq_zero_add]
  have hneg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) :=
    tsum_congr fun n => by congr 1
  rw [hneg]
  rfl

/-- Helper: split a summable `ℤ`-indexed real series into `0`, positive `n + 1`, and negative `-(n + 1)`. -/
lemma tsum_int_split_real {f : ℤ → ℝ} (hf : Summable f) :
    (∑' q : ℤ, f q) = f 0 + (∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  have h1 : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective (fun _ _ h => Int.ofNat.inj h)
  have h2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.comp_injective (fun a b h => by omega)
  have hsplit := tsum_of_nat_of_neg_add_one h1 h2
  rw [hsplit, h1.tsum_eq_zero_add]
  have hneg : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) :=
    tsum_congr fun n => by congr 1
  rw [hneg]
  rfl

/-- Helper: for `0 ≤ r < 1` and `m : ℕ`, `(n : ℝ) ^ m * r ^ n` is summable on `ℕ`. -/
lemma summable_nat_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ m * r ^ n) := by
  by_cases hr : r = 0
  · rw [hr]
    refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn => ?_
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    -- Bound `(n : ℝ)^m * r^n ≤ C * ((1 + r) / 2)^n`
    let ρ : ℝ := (1 + r) / 2
    have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hratio_lt : r / ρ < 1 := by
      rw [div_lt_one hρ0]; dsimp only [ρ]; linarith
    have hratio_pos : 0 < r / ρ := div_pos hrpos hρ0
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ m * (r / ρ) ^ n) atTop (𝓝 0) := by
      have hlog : 0 < -Real.log (r / ρ) := neg_pos.mpr (Real.log_neg hratio_pos hratio_lt)
      have ht := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
      have hcomp := ht.comp (Filter.Tendsto.const_mul_atTop hlog tendsto_natCast_atTop_atTop)
      have hdiv := hcomp.div_const ((-Real.log (r / ρ)) ^ m)
      rw [zero_div] at hdiv
      refine hdiv.congr fun n => ?_
      dsimp only [Function.comp_def]
      have hne : (-Real.log (r / ρ)) ^ m ≠ 0 := pow_ne_zero m hlog.ne'
      rw [mul_pow, show -(-Real.log (r / ρ) * (n : ℝ)) = (n : ℝ) * Real.log (r / ρ) by ring,
        Real.exp_natCast_mul, Real.exp_log hratio_pos]
      field_simp [hne]
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ m * (r / ρ) ^ n ≤ 1 :=
      htend.eventually (Iic_mem_nhds zero_lt_one)
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev
    have hgeom : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ0.le hρ1
    refine Summable.of_nonneg_of_le (fun n => by positivity) (f := fun n : ℕ =>
        if n < N0 then (n : ℝ) ^ m * r ^ n else ρ ^ n) (fun n => ?_) ?_
    · split_ifs with hn
      · exact le_rfl
      · have hle := hN0 n (by omega)
        rw [div_pow, mul_div_assoc', div_le_one (pow_pos hρ0 n)] at hle
        exact hle
    · have hfin : Summable (fun n : ℕ => if n < N0 then (n : ℝ) ^ m * r ^ n - ρ ^ n else 0) :=
        summable_of_ne_finset_zero (s := Finset.range N0) fun n hn => by
          have : ¬ n < N0 := by simpa [Finset.mem_range] using hn
          simp [this]
      refine (hfin.add hgeom).congr fun n => ?_
      split_ifs <;> ring

/-- Nonnegativity of `geomReg lam` for `0 ≤ lam`. -/
lemma geomReg_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (q : ℤ) : 0 ≤ geomReg lam q :=
  pow_nonneg h0 _

/-- Summability of `geomReg lam` for `0 ≤ lam < 1`. -/
lemma geomReg_summable {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) : Summable (geomReg lam) := by
  have hg : Summable (fun n : ℕ => lam ^ n) := summable_geometric_of_lt_one h0 h1
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hg.congr fun n => by simp [geomReg], hg.congr fun n => by simp [geomReg]⟩

/-- Finite second moment of `geomReg lam` for `0 ≤ lam < 1`. -/
lemma geomReg_summable_sq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) :
    Summable (fun q : ℤ => geomReg lam q * (q : ℝ) ^ 2) := by
  have hg := summable_nat_pow_mul_geom h0 h1 2
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hg.congr fun n => by simp [geomReg, mul_comm],
    hg.congr fun n => by simp [geomReg, mul_comm]⟩

/-- **Exact Poisson-kernel closed form of `regGen (geomReg lam) γ` (`0 ≤ lam < 1`):**
`regGen (geomReg lam) γ = (1 - lam²) / (1 - 2 lam cos γ + lam²)`. -/
theorem regGen_geomReg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (γ : ℝ) :
    regGen (geomReg lam) γ =
      (((1 - lam ^ 2) / (1 - 2 * lam * Real.cos γ + lam ^ 2) : ℝ) : ℂ) := by
  have hsumC : Summable (fun q : ℤ => (geomReg lam q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
    refine Summable.of_norm_bounded (geomReg_summable h0 h1) fun q => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (geomReg_nonneg h0 q),
      show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  unfold regGen
  rw [tsum_int_split_complex hsumC]
  let z : ℂ := (lam : ℂ) * Complex.exp (Complex.I * (γ : ℂ))
  let w : ℂ := (lam : ℂ) * Complex.exp (-Complex.I * (γ : ℂ))
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_exp_I_mul_real, mul_one]
    exact h1
  have hw_norm : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0,
      show -Complex.I * (γ : ℂ) = Complex.I * ((-γ : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
    exact h1
  have hpos : (∑' n : ℕ, (geomReg lam ((n + 1 : ℕ) : ℤ) : ℂ) *
      Complex.exp (Complex.I * (γ : ℂ) * (((n + 1 : ℕ) : ℤ) : ℂ))) = z * (1 - z)⁻¹ := by
    have hrew : ∀ n : ℕ, (geomReg lam ((n + 1 : ℕ) : ℤ) : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * (((n + 1 : ℕ) : ℤ) : ℂ)) = z * z ^ n := fun n => by
      dsimp only [geomReg, z]
      rw [Int.natAbs_natCast, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow, pow_succ']
      push_cast
      have hexp : Complex.exp (Complex.I * (γ : ℂ) * ((n : ℂ) + 1)) =
          Complex.exp ((n : ℂ) * (Complex.I * (γ : ℂ))) * Complex.exp (Complex.I * (γ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_norm]
  have hneg : (∑' n : ℕ, (geomReg lam (-((n + 1 : ℕ) : ℤ)) : ℂ) *
      Complex.exp (Complex.I * (γ : ℂ) * (((-((n + 1 : ℕ) : ℤ) : ℤ)) : ℂ))) = w * (1 - w)⁻¹ := by
    have hrew : ∀ n : ℕ, (geomReg lam (-((n + 1 : ℕ) : ℤ)) : ℂ) *
        Complex.exp (Complex.I * (γ : ℂ) * (((-((n + 1 : ℕ) : ℤ) : ℤ)) : ℂ)) = w * w ^ n := fun n => by
      dsimp only [geomReg, w]
      rw [Int.natAbs_neg, Int.natAbs_natCast, mul_pow, ← Complex.exp_natCast_mul, Complex.ofReal_pow, pow_succ']
      push_cast
      have hexp : Complex.exp (Complex.I * (γ : ℂ) * -((n : ℂ) + 1)) =
          Complex.exp ((n : ℂ) * (-Complex.I * (γ : ℂ))) * Complex.exp (-Complex.I * (γ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one hw_norm]
  have h0_term : (geomReg lam 0 : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * ((0 : ℤ) : ℂ)) = 1 := by
    simp [geomReg]
  rw [h0_term, hpos, hneg]
  have h1z : 1 - z ≠ 0 := by
    intro h; have : z = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hz_norm; exact lt_irrefl _ hz_norm
  have h1w : 1 - w ≠ 0 := by
    intro h; have : w = 1 := (sub_eq_zero.mp h).symm; rw [this, norm_one] at hw_norm; exact lt_irrefl _ hw_norm
  have hzw : z * w = (lam : ℂ) ^ 2 := by
    dsimp only [z, w]
    calc (lam : ℂ) * Complex.exp (Complex.I * (γ : ℂ)) * ((lam : ℂ) * Complex.exp (-Complex.I * (γ : ℂ)))
        = (lam : ℂ) ^ 2 * Complex.exp (Complex.I * (γ : ℂ) + -Complex.I * (γ : ℂ)) := by
            rw [Complex.exp_add]; ring
      _ = (lam : ℂ) ^ 2 := by simp
  have hzpw : z + w = 2 * (lam : ℂ) * (Real.cos γ : ℂ) := by
    dsimp only [z, w]
    have hcos : Complex.exp (Complex.I * (γ : ℂ)) + Complex.exp (-Complex.I * (γ : ℂ)) =
        2 * (Real.cos γ : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, mul_comm Complex.I (γ : ℂ),
        show -Complex.I * (γ : ℂ) = -((γ : ℂ) * Complex.I) by ring]
      ring
    calc (lam : ℂ) * Complex.exp (Complex.I * (γ : ℂ)) + (lam : ℂ) * Complex.exp (-Complex.I * (γ : ℂ))
        = (lam : ℂ) * (Complex.exp (Complex.I * (γ : ℂ)) + Complex.exp (-Complex.I * (γ : ℂ))) := by ring
      _ = _ := by rw [hcos]; ring
  have hden_pos : 0 < 1 - 2 * lam * Real.cos γ + lam ^ 2 := by
    have hcos_le : Real.cos γ ≤ 1 := Real.cos_le_one γ
    nlinarith [sq_nonneg (1 - lam)]
  have hdenC : (1 - 2 * (lam : ℂ) * (Real.cos γ : ℂ) + (lam : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden_pos.ne'
  have hprod : (1 - z) * (1 - w) = 1 - 2 * (lam : ℂ) * (Real.cos γ : ℂ) + (lam : ℂ) ^ 2 := by
    calc (1 - z) * (1 - w) = 1 - (z + w) + z * w := by ring
      _ = _ := by rw [hzpw, hzw]
  push_cast
  rw [← Complex.ofReal_cos, ← hprod]
  field_simp [h1z, h1w]
  calc (1 - z + z) * (1 - w) + (1 - z) * w = 1 - z * w := by ring
    _ = 1 - (lam : ℂ) ^ 2 := by rw [hzw]

/-- **Geometric regulator strict positivity & empty zero set (`0 ≤ lam < 1`):**
for all `γ : ℝ`, `regGen (geomReg lam) γ` is real, satisfies
`(1 - lam) / (1 + lam) ≤ (regGen (geomReg lam) γ).re`, and never vanishes. -/
theorem regGen_geomReg_pos {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (γ : ℝ) :
    (regGen (geomReg lam) γ).im = 0 ∧
    (1 - lam) / (1 + lam) ≤ (regGen (geomReg lam) γ).re ∧
    0 < (regGen (geomReg lam) γ).re ∧
    regGen (geomReg lam) γ ≠ 0 := by
  rw [regGen_geomReg h0 h1 γ]
  have hden_pos : 0 < 1 - 2 * lam * Real.cos γ + lam ^ 2 := by
    nlinarith [Real.cos_le_one γ, sq_nonneg (1 - lam)]
  have hden_le : 1 - 2 * lam * Real.cos γ + lam ^ 2 ≤ (1 + lam) ^ 2 := by
    nlinarith [Real.neg_one_le_cos γ]
  have hnum_pos : 0 < 1 - lam ^ 2 := by nlinarith
  have hlb : (1 - lam) / (1 + lam) ≤ (1 - lam ^ 2) / (1 - 2 * lam * Real.cos γ + lam ^ 2) := by
    have h1 : (1 - lam) / (1 + lam) = (1 - lam ^ 2) / (1 + lam) ^ 2 := by
      have hp : 1 + lam ≠ 0 := by linarith
      field_simp [hp]; ring
    rw [h1]
    exact div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_le
  have hpos : 0 < (1 - lam ^ 2) / (1 - 2 * lam * Real.cos γ + lam ^ 2) := div_pos hnum_pos hden_pos
  refine ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hlb,
    by rw [Complex.ofReal_re]; exact hpos, ?_⟩
  exact_mod_cast hpos.ne'

/-- Nonnegativity of `gaussReg σ`. -/
lemma gaussReg_nonneg (σ : ℝ) (q : ℤ) : 0 ≤ gaussReg σ q :=
  (Real.exp_pos _).le

/-- Summability of `gaussReg σ` for `0 < σ`. -/
lemma gaussReg_summable {σ : ℝ} (hσ : 0 < σ) : Summable (gaussReg σ) := by
  have hc : 0 < 1 / (2 * σ ^ 2) := by positivity
  refine (summable_exp_neg_mul_int_sq hc).congr fun q => ?_
  unfold gaussReg; congr 1; ring

/-- Finite second moment of `gaussReg σ` for `0 < σ`. -/
lemma gaussReg_summable_sq {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun q : ℤ => gaussReg σ q * (q : ℝ) ^ 2) := by
  have hc : 0 < 1 / (4 * σ ^ 2) := by positivity
  refine ((summable_exp_neg_mul_int_sq hc).mul_left (4 * σ ^ 2)).of_nonneg_of_le
    (fun q => mul_nonneg (gaussReg_nonneg σ q) (sq_nonneg _)) fun q => ?_
  unfold gaussReg
  -- Use `u * exp(-u) ≤ 1` with `u = q^2 / (4 σ^2)`
  have hu : (q : ℝ) ^ 2 / (4 * σ ^ 2) ≤ Real.exp ((q : ℝ) ^ 2 / (4 * σ ^ 2)) := by
    linarith [Real.add_one_le_exp ((q : ℝ) ^ 2 / (4 * σ ^ 2))]
  have h1 : Real.exp (-((q : ℝ) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-((q : ℝ) ^ 2) / (4 * σ ^ 2)) * Real.exp (-((q : ℝ) ^ 2) / (4 * σ ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-((q : ℝ) ^ 2) / (4 * σ ^ 2)) * ((q : ℝ) ^ 2 / (4 * σ ^ 2)) ≤ 1 := by
    calc Real.exp (-((q : ℝ) ^ 2) / (4 * σ ^ 2)) * ((q : ℝ) ^ 2 / (4 * σ ^ 2))
        ≤ Real.exp (-((q : ℝ) ^ 2) / (4 * σ ^ 2)) * Real.exp ((q : ℝ) ^ 2 / (4 * σ ^ 2)) :=
          mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
      _ = 1 := Real.exp_zero
  calc Real.exp (-((q : ℝ) ^ 2) / (2 * σ ^ 2)) * (q : ℝ) ^ 2
      = 4 * σ ^ 2 * Real.exp (-(1 / (4 * σ ^ 2)) * (q : ℝ) ^ 2) *
          (Real.exp (-((q : ℝ) ^ 2) / (4 * σ ^ 2)) * ((q : ℝ) ^ 2 / (4 * σ ^ 2))) := by
          rw [h1, show -(1 / (4 * σ ^ 2)) * (q : ℝ) ^ 2 = -((q : ℝ) ^ 2) / (4 * σ ^ 2) by ring]
          field_simp [hσ.ne']
    _ ≤ 4 * σ ^ 2 * Real.exp (-(1 / (4 * σ ^ 2)) * (q : ℝ) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * σ ^ 2 * Real.exp (-(1 / (4 * σ ^ 2)) * (q : ℝ) ^ 2) := mul_one _

/-- Bijection `m ↦ -m` on `ℤ` with definitional inverse for fast reindexing of `tsum`s. -/
def negIntEquiv : ℤ ≃ ℤ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg

/-- **Exact Poisson-theta identity for `regGen (gaussReg σ) γ` (`0 < σ`):**
`regGen (gaussReg σ) γ = √(2 π) σ ∑'_{m : ℤ} exp(-(σ² / 2) (γ + 2 π m)²)`. -/
theorem regGen_gaussReg {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    regGen (gaussReg σ) γ =
      ((Real.sqrt (2 * Real.pi) * σ *
        ∑' m : ℤ, Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℝ) : ℂ) := by
  let bR : ℝ := 1 / (2 * Real.pi * σ ^ 2)
  have hbR : 0 < bR := by dsimp only [bR]; positivity
  let aC : ℂ := Complex.I * ((γ / (2 * Real.pi) : ℝ) : ℂ)
  have hb_re : 0 < ((bR : ℂ)).re := by simpa using hbR
  have hpois := Complex.tsum_exp_neg_quadratic hb_re aC
  have hLHS : regGen (gaussReg σ) γ =
      ∑' q : ℤ, Complex.exp (-(Real.pi : ℂ) * (bR : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * aC * (q : ℂ)) := by
    unfold regGen gaussReg
    refine tsum_congr fun q => ?_
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hq1 : -(Real.pi : ℂ) * (bR : ℂ) * (q : ℂ) ^ 2 = (((-((q : ℝ) ^ 2) / (2 * σ ^ 2) : ℝ) : ℂ)) := by
      have hreal : -Real.pi * bR * (q : ℝ) ^ 2 = -((q : ℝ) ^ 2) / (2 * σ ^ 2) := by
        dsimp only [bR]; field_simp [Real.pi_ne_zero, hσ.ne']
      rw [← hreal]; push_cast; rfl
    have hq2 : 2 * (Real.pi : ℂ) * aC * (q : ℂ) = Complex.I * (γ : ℂ) * (q : ℂ) := by
      dsimp only [aC]
      have hreal : 2 * Real.pi * (γ / (2 * Real.pi)) = γ := by field_simp [Real.pi_ne_zero]
      calc 2 * (Real.pi : ℂ) * (Complex.I * ((γ / (2 * Real.pi) : ℝ) : ℂ)) * (q : ℂ)
          = Complex.I * (((2 * Real.pi * (γ / (2 * Real.pi)) : ℝ) : ℂ)) * (q : ℂ) := by push_cast; ring
        _ = Complex.I * (γ : ℂ) * (q : ℂ) := by rw [hreal]
    rw [hq1, hq2]
  have hcpow : (1 / (bR : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hbR.le, one_div, ← Complex.ofReal_inv]
    congr 1
    dsimp only [bR]
    rw [one_div, Real.inv_rpow (by positivity), inv_inv, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  have hsum_eq : (∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (bR : ℂ) * ((n : ℂ) + Complex.I * aC) ^ 2)) =
      ∑' m : ℤ, ((Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℝ) : ℂ) := by
    let F : ℤ → ℂ := fun n => Complex.exp (-(Real.pi : ℂ) / (bR : ℂ) * ((n : ℂ) + Complex.I * aC) ^ 2)
    change (∑' n : ℤ, F n) = _
    rw [← negIntEquiv.tsum_eq F]
    refine tsum_congr fun m => ?_
    dsimp only [F, negIntEquiv, Equiv.coe_fn_mk]
    rw [Complex.ofReal_exp]
    congr 1
    have hIa : Complex.I * aC = (((-(γ / (2 * Real.pi)) : ℝ) : ℂ)) := by
      dsimp only [aC]; rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.ofReal_neg]
    have hdivR : -(Real.pi : ℂ) / (bR : ℂ) = (((-(2 * Real.pi ^ 2 * σ ^ 2) : ℝ) : ℂ)) := by
      have hr : -Real.pi / bR = -(2 * Real.pi ^ 2 * σ ^ 2) := by
        dsimp only [bR]; field_simp [Real.pi_ne_zero, hσ.ne']
      rw [← hr]; push_cast; rfl
    have hexpR : -(2 * Real.pi ^ 2 * σ ^ 2) * (-(m : ℝ) + -(γ / (2 * Real.pi))) ^ 2 =
        -(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hIa, hdivR]
    calc (((-(2 * Real.pi ^ 2 * σ ^ 2) : ℝ) : ℂ)) * (((-m : ℤ) : ℂ) + (((-(γ / (2 * Real.pi)) : ℝ) : ℂ))) ^ 2
        = (((-(2 * Real.pi ^ 2 * σ ^ 2) * (-(m : ℝ) + -(γ / (2 * Real.pi))) ^ 2 : ℝ) : ℂ)) := by
            push_cast; rfl
      _ = _ := by rw [hexpR]
  rw [hLHS, hpois, hcpow, hsum_eq, ← Complex.ofReal_tsum, ← Complex.ofReal_mul]

/-- **Gaussian regulator strict positivity & uniform positive lower bound (`0 < σ`):**
for all `γ : ℝ`, `regGen (gaussReg σ) γ` is real, satisfies
`√(2 π) σ exp(-π² σ² / 2) ≤ (regGen (gaussReg σ) γ).re`, and never vanishes. -/
theorem regGen_gaussReg_pos {σ : ℝ} (hσ : 0 < σ) (γ : ℝ) :
    (regGen (gaussReg σ) γ).im = 0 ∧
    Real.sqrt (2 * Real.pi) * σ * Real.exp (-(Real.pi ^ 2 * σ ^ 2 / 2)) ≤ (regGen (gaussReg σ) γ).re ∧
    0 < (regGen (gaussReg σ) γ).re ∧
    regGen (gaussReg σ) γ ≠ 0 := by
  rw [regGen_gaussReg hσ γ]
  obtain ⟨k, hk⟩ := wrap_sub_eq_int_mul γ
  have hwrap_abs : |γ + 2 * Real.pi * ((-k : ℤ) : ℝ)| ≤ Real.pi := by
    have heq : γ + 2 * Real.pi * ((-k : ℤ) : ℝ) = wrap γ := by rw [Int.cast_neg]; linarith
    rw [heq, abs_le]
    exact ⟨(wrap_gt_neg_pi γ).le, wrap_le_pi γ⟩
  have hsum_m : Summable (fun m : ℤ => Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2)) := by
    have hshift : Summable (fun m : ℤ => Real.exp (-(σ ^ 2 * Real.pi ^ 2) * (m : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq (by positivity)
    -- Bound `(γ + 2π m)^2 ≥ 2 π^2 m^2 - γ^2`
    refine (hshift.mul_left (Real.exp ((σ ^ 2 / 2) * γ ^ 2))).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) fun m => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (γ + Real.pi * (m : ℝ)) ^ 2 := sq_nonneg _
    have hineq : 2 * Real.pi ^ 2 * (m : ℝ) ^ 2 - γ ^ 2 ≤ (γ + 2 * Real.pi * (m : ℝ)) ^ 2 := by
      nlinarith [hsq]
    nlinarith [sq_nonneg σ]
  have hterm : Real.exp (-(Real.pi ^ 2 * σ ^ 2 / 2)) ≤
      Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * ((-k : ℤ) : ℝ)) ^ 2) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (γ + 2 * Real.pi * ((-k : ℤ) : ℝ)) ^ 2 ≤ Real.pi ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg Real.pi_pos.le])
    nlinarith [sq_nonneg σ]
  have hle_sum : Real.exp (-(Real.pi ^ 2 * σ ^ 2 / 2)) ≤
      ∑' m : ℤ, Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) :=
    hterm.trans (hsum_m.le_tsum (-k) (fun m _ => (Real.exp_pos _).le))
  have hlb : Real.sqrt (2 * Real.pi) * σ * Real.exp (-(Real.pi ^ 2 * σ ^ 2 / 2)) ≤
      Real.sqrt (2 * Real.pi) * σ *
        ∑' m : ℤ, Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hle_sum (by positivity)
  have hpos : 0 < Real.sqrt (2 * Real.pi) * σ *
      ∑' m : ℤ, Real.exp (-(σ ^ 2 / 2) * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) :=
    lt_of_lt_of_le (by positivity) hlb
  refine ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact hlb,
    by rw [Complex.ofReal_re]; exact hpos, ?_⟩
  exact_mod_cast hpos.ne'

/-- Nonnegativity of `triReg N`. -/
lemma triReg_nonneg (N : ℕ) (q : ℤ) : 0 ≤ triReg N q :=
  le_max_left _ _

/-- Compact support of `triReg N`: vanishes whenever `|q| ≥ N` (`1 ≤ N`). -/
lemma triReg_eq_zero_of_ge {N : ℕ} (hN : 1 ≤ N) {q : ℤ} (hq : (N : ℤ) ≤ |q|) :
    triReg N q = 0 := by
  unfold triReg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have habs : (N : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast hq
  have hle : 1 - |(q : ℝ)| / (N : ℝ) ≤ 0 := by
    rw [sub_nonpos, one_le_div hNpos]; exact habs
  exact max_eq_left hle

/-- Value of `triReg N q` inside `|q| < N`. -/
lemma triReg_eq_of_lt {N : ℕ} (hN : 1 ≤ N) {q : ℤ} (hq : |q| < (N : ℤ)) :
    triReg N q = 1 - |(q : ℝ)| / (N : ℝ) := by
  unfold triReg
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have habs : |(q : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hq.le
  exact max_eq_right (by rw [sub_nonneg, div_le_one hNpos]; exact habs)

/-- Summability of `triReg N` (`1 ≤ N`). -/
lemma triReg_summable {N : ℕ} (hN : 1 ≤ N) : Summable (triReg N) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun q hq => by
    apply triReg_eq_zero_of_ge hN
    simp only [Finset.mem_Icc] at hq
    rw [le_abs]; omega

/-- Finite second moment of `triReg N` (`1 ≤ N`). -/
lemma triReg_summable_sq {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun q : ℤ => triReg N q * (q : ℝ) ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun q hq => by
    have h0 : triReg N q = 0 := triReg_eq_zero_of_ge hN (by
      simp only [Finset.mem_Icc] at hq; rw [le_abs]; omega)
    simp [h0]

/-- **Exact Fejér-kernel identity for `regGen (triReg N) γ` (`1 ≤ N`):**
`regGen (triReg N) γ = (1 / N) * ‖∑ k ∈ Finset.range N, exp(i γ k)‖²`. -/
theorem regGen_triReg_eq_fejer {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) :
    regGen (triReg N) γ =
      ((((1 / (N : ℝ)) *
        ‖∑ k ∈ Finset.range N, Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))‖ ^ 2 : ℝ)) : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  -- Expand `‖S‖^2 = S * conj S = ∑_{j<N} ∑_{k<N} exp(i γ (j - k))`
  let S : ℂ := ∑ k ∈ Finset.range N, Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))
  have hnormSq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hconj : starRingEnd ℂ S =
      ∑ k ∈ Finset.range N, Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ)) := by
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_conj]
    congr 1; simp
  have hdouble : S * starRingEnd ℂ S =
      ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        Complex.exp (Complex.I * (γ : ℂ) * ((j : ℤ) - (k : ℤ) : ℂ)) := by
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  -- Group pairs `(j, k) ∈ range N × range N` by `q = (j : ℤ) - k ∈ Ioo (-N) N`
  have hgroup : (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
        Complex.exp (Complex.I * (γ : ℂ) * ((j : ℤ) - (k : ℤ) : ℂ))) =
      ∑ q ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ),
        (((N : ℝ) - |(q : ℝ)| : ℝ) : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ Finset.range N ×ˢ Finset.range N,
        ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(N : ℤ)) (N : ℤ) := fun p hp => by
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Ioo]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_congr rfl (fun p hp => by
      simp only [Finset.mem_filter] at hp
      rw [show ((p.1 : ℤ) : ℂ) - ((p.2 : ℤ) : ℂ) = (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) by push_cast; rfl,
        hp.2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Count pairs `(j, k) ∈ range N × range N` with `(j : ℤ) - k = q`: equals `N - q.natAbs`
    have hcard : ((Finset.range N ×ˢ Finset.range N).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = q).card =
        N - q.natAbs := by
      simp only [Finset.mem_Ioo] at hq
      rcases le_or_gt 0 q with hq0 | hq0
      · lift q to ℕ using hq0
        have hqlt : q < N := by omega
        have hbij : ((Finset.range N ×ˢ Finset.range N).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = (q : ℤ)) =
            (Finset.range (N - q)).image (fun k => (k + q, k)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · intro ⟨⟨hj, hk⟩, hdiff⟩
            refine ⟨k, by omega, by omega, rfl⟩
          · rintro ⟨k', hk', rfl, rfl⟩
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range,
          Int.natAbs_natCast]
      · have hqneg : 0 ≤ -q := by omega
        obtain ⟨d, hd⟩ : ∃ d : ℕ, -q = (d : ℤ) := ⟨(-q).toNat, by omega⟩
        have hdlt : d < N := by omega
        have hbij : ((Finset.range N ×ˢ Finset.range N).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = q) =
            (Finset.range (N - d)).image (fun j => (j, j + d)) := by
          ext ⟨j, k⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
            Prod.mk.injEq]
          constructor
          · intro ⟨⟨hj, hk⟩, hdiff⟩
            refine ⟨j, by omega, rfl, by omega⟩
          · rintro ⟨j', hj', rfl, rfl⟩
            exact ⟨⟨by omega, by omega⟩, by omega⟩
        have hna : q.natAbs = d := by omega
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range, hna]
    rw [hcard]
    simp only [Finset.mem_Ioo] at hq
    have hna_le : q.natAbs ≤ N := by omega
    have habs : |(q : ℝ)| = (q.natAbs : ℝ) := by
      rcases Int.natAbs_eq q with h | h
      · conv_lhs => rw [h]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_lhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [habs, Nat.cast_sub hna_le]; push_cast; rfl
  -- Compare with `regGen (triReg N) γ`
  unfold regGen
  rw [tsum_eq_sum (s := Finset.Ioo (-(N : ℤ)) (N : ℤ)) fun q hq => by
    have h0 : triReg N q = 0 := triReg_eq_zero_of_ge hN (by
      simp only [Finset.mem_Ioo] at hq; rw [le_abs]; omega)
    simp [h0]]
  rw [Complex.ofReal_mul, hnormSq, hdouble, hgroup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hlt : |q| < (N : ℤ) := by simp only [Finset.mem_Ioo] at hq; rw [abs_lt]; exact hq
  rw [triReg_eq_of_lt hN hlt]
  push_cast; field_simp [hNC]

/-- Closed trigonometric form of the Fejér kernel:
`sin²(γ / 2) * (regGen (triReg N) γ).re = (1 / N) * sin²(N γ / 2)` for `1 ≤ N`. -/
lemma sin_sq_mul_regGen_triReg {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) :
    Real.sin (γ / 2) ^ 2 * (regGen (triReg N) γ).re =
      (1 / (N : ℝ)) * Real.sin ((N : ℝ) * γ / 2) ^ 2 := by
  rw [regGen_triReg_eq_fejer hN γ, Complex.ofReal_re]
  -- Evaluate `2 i sin(γ/2) * ∑_{k<N} e^{i γ k} = e^{i γ (N - 1/2)} - e^{-i γ / 2} = e^{i γ (N-1)/2} * 2 i sin(N γ / 2)`
  have htel : (Complex.exp (Complex.I * (γ : ℂ)) - 1) *
      (∑ k ∈ Finset.range N, Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))) =
      Complex.exp (Complex.I * (γ : ℂ) * (N : ℂ)) - 1 := by
    clear hN
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hexp : Complex.exp (Complex.I * (γ : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (m : ℂ)) =
          Complex.exp (Complex.I * (γ : ℂ) * ((m + 1 : ℕ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [sub_mul, one_mul, hexp]; ring
  have hnorm_sub : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    intro θ
    have hsin : 2 * Complex.I * (Real.sin (θ / 2) : ℂ) =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) - Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sin, Complex.sin, mul_comm Complex.I ((θ / 2 : ℝ) : ℂ),
        show -Complex.I * ((θ / 2 : ℝ) : ℂ) = -(((θ / 2 : ℝ) : ℂ) * Complex.I) by ring]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hfac : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
        Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
      rw [hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have ha : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) := by push_cast; ring
      have hb : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
      rw [ha, hb, Complex.exp_zero]
    rw [hfac, norm_mul, norm_exp_I_mul_real, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_eq := congrArg (fun z : ℂ => ‖z‖ ^ 2) htel
  rw [norm_mul, mul_pow, hnorm_sub γ,
    show Complex.I * (γ : ℂ) * (N : ℂ) = Complex.I * (((N : ℝ) * γ : ℝ) : ℂ) by push_cast; ring,
    hnorm_sub ((N : ℝ) * γ)] at hnorm_eq
  have hsq : 4 * Real.sin (γ / 2) ^ 2 *
      ‖∑ k ∈ Finset.range N, Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))‖ ^ 2 =
      4 * Real.sin ((N : ℝ) * γ / 2) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs] at hnorm_eq
    norm_num at hnorm_eq
    exact hnorm_eq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  nlinarith [div_mul_cancel₀ (1 : ℝ) hNpos.ne', hsq]

/-- **Triangular / Fejér regulator nonnegativity & exact zero-set characterization (`1 ≤ N`):**
- `(regGen (triReg N) γ).im = 0 ∧ 0 ≤ (regGen (triReg N) γ).re` for all `γ : ℝ`;
- `regGen (triReg N) γ = 0 ↔ (∃ m : ℤ, (N : ℝ) * γ = 2 * Real.pi * (m : ℝ)) ∧ ¬ (∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ))`. -/
theorem regGen_triReg_nonneg_and_zero_iff {N : ℕ} (hN : 1 ≤ N) (γ : ℝ) :
    (regGen (triReg N) γ).im = 0 ∧
    0 ≤ (regGen (triReg N) γ).re ∧
    (regGen (triReg N) γ = 0 ↔
      (∃ m : ℤ, (N : ℝ) * γ = 2 * Real.pi * (m : ℝ)) ∧
      ¬ (∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ))) := by
  have hfejer := regGen_triReg_eq_fejer hN γ
  have him : (regGen (triReg N) γ).im = 0 := by rw [hfejer]; exact Complex.ofReal_im _
  have hre_nn : 0 ≤ (regGen (triReg N) γ).re := by rw [hfejer, Complex.ofReal_re]; positivity
  refine ⟨him, hre_nn, ?_⟩
  have hre0 : regGen (triReg N) γ = 0 ↔ (regGen (triReg N) γ).re = 0 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply Complex.ext <;> simp [h, him]
  rw [hre0]
  have htrig := sin_sq_mul_regGen_triReg hN γ
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  constructor
  · intro h0
    have hnotint : ¬ ∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ) := by
      rintro ⟨k, rfl⟩
      have hexp : ∀ j : ℕ, Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (j : ℂ)) = 1 := by
        intro j
        rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (j : ℂ) =
          (((k * (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
          cexp_int_mul_two_pi_I]
      rw [hfejer, Complex.ofReal_re] at h0
      simp_rw [hexp] at h0
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast] at h0
      have hpos : 0 < (1 / (N : ℝ)) * (N : ℝ) ^ 2 := by positivity
      linarith
    rw [h0, mul_zero] at htrig
    have hsin0 : Real.sin ((N : ℝ) * γ / 2) = 0 := by
      have hsq0 : Real.sin ((N : ℝ) * γ / 2) ^ 2 = 0 := by
        have := mul_eq_zero.mp htrig.symm
        exact this.resolve_left (by positivity : (1 / (N : ℝ)) ≠ 0)
      exact sq_eq_zero_iff.mp hsq0
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    exact ⟨⟨m, by linarith⟩, hnotint⟩
  · rintro ⟨⟨m, hm⟩, hnotint⟩
    have hsin_ne : Real.sin (γ / 2) ≠ 0 := by
      intro hs
      rw [Real.sin_eq_zero_iff] at hs
      obtain ⟨k, hk⟩ := hs
      exact hnotint ⟨k, by linarith⟩
    have hsinN : Real.sin ((N : ℝ) * γ / 2) = 0 := by
      rw [hm, show 2 * Real.pi * (m : ℝ) / 2 = (m : ℝ) * Real.pi by ring, Real.sin_int_mul_pi]
    rw [hsinN, zero_pow two_ne_zero, mul_zero] at htrig
    exact (mul_eq_zero.mp htrig).resolve_left (pow_ne_zero 2 hsin_ne)

/-- **Every zero of `regGen (triReg N)` has exact order 2 (`M_0 = M_1 = 0`, `M_2 = -N / (2 sin²(γ/2)) ≠ 0`):**
holds for every `1 ≤ N` and every `γ0 : ℝ` with `regGen (triReg N) γ0 = 0`. -/
theorem regGen_triReg_order2_at_zero {N : ℕ} (hN : 1 ≤ N) {γ0 : ℝ}
    (h0 : regGen (triReg N) γ0 = 0) :
    regMom (triReg N) γ0 1 = 0 ∧
    regMom (triReg N) γ0 2 = -((N : ℂ) / (2 * (Real.sin (γ0 / 2) : ℂ) ^ 2)) ∧
    regMom (triReg N) γ0 2 ≠ 0 := by
  have hzero := (regGen_triReg_nonneg_and_zero_iff hN γ0).2.2.mp h0
  obtain ⟨⟨m, hm⟩, hnotint⟩ := hzero
  have hsin_ne : Real.sin (γ0 / 2) ≠ 0 := by
    intro hs
    rw [Real.sin_eq_zero_iff] at hs
    obtain ⟨k, hk⟩ := hs
    exact hnotint ⟨k, by linarith⟩
  let S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsupp : ∀ q : ℤ, q ∉ S → triReg N q = 0 := fun q hq => by
    apply triReg_eq_zero_of_ge hN
    simp only [S, Finset.mem_Icc] at hq; rw [le_abs]; omega
  -- First and second derivatives of `t ↦ regGen (triReg N) t`
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => regGen (triReg N) x) (Complex.I * regMom (triReg N) t 1) t := by
    intro t
    have heq : (fun x : ℝ => regGen (triReg N) x) =
        fun x : ℝ => ∑ q ∈ S, (triReg N q : ℂ) * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) := by
      ext x; unfold regGen
      exact tsum_eq_sum (s := S) fun q hq => by rw [hsupp q hq]; simp
    have hmom1 : regMom (triReg N) t 1 =
        ∑ q ∈ S, (triReg N q : ℂ) * (q : ℂ) ^ 1 * Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) := by
      unfold regMom
      exact tsum_eq_sum (s := S) fun q hq => by rw [hsupp q hq]; simp
    rw [heq, hmom1, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun q _ => ?_
    have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (q : ℂ)
    convert hlin.cexp.const_mul (triReg N q : ℂ) using 1; ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => regMom (triReg N) x 1) (Complex.I * regMom (triReg N) t 2) t := by
    intro t
    have heq : (fun x : ℝ => regMom (triReg N) x 1) =
        fun x : ℝ => ∑ q ∈ S, (triReg N q : ℂ) * (q : ℂ) ^ 1 * Complex.exp (Complex.I * (x : ℂ) * (q : ℂ)) := by
      ext x; unfold regMom
      exact tsum_eq_sum (s := S) fun q hq => by rw [hsupp q hq]; simp
    have hmom2 : regMom (triReg N) t 2 =
        ∑ q ∈ S, (triReg N q : ℂ) * (q : ℂ) ^ 2 * Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) := by
      unfold regMom
      exact tsum_eq_sum (s := S) fun q hq => by rw [hsupp q hq]; simp
    rw [heq, hmom2, Finset.mul_sum]
    refine HasDerivAt.fun_sum fun q _ => ?_
    have hlin : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I).mul_const (q : ℂ)
    convert hlin.cexp.const_mul ((triReg N q : ℂ) * (q : ℂ) ^ 1) using 1; ring
  -- `regGen (triReg N)` is real and `≥ 0`, attaining minimum `0` at `γ0`, hence `M_1(γ0) = 0`
  have hre_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (regGen (triReg N) x).re)
      ((Complex.I * regMom (triReg N) t 1).re) t := fun t =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t))
  have him_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (regGen (triReg N) x).im)
      ((Complex.I * regMom (triReg N) t 1).im) t := fun t =>
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd1 t))
  have hmin : IsLocalMin (fun x : ℝ => (regGen (triReg N) x).re) γ0 :=
    Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [h0, Complex.zero_re]
      exact (regGen_triReg_nonneg_and_zero_iff hN x).2.1
  have hre_d0 : (Complex.I * regMom (triReg N) γ0 1).re = 0 :=
    hmin.hasDerivAt_eq_zero (hre_deriv γ0)
  have him_d0 : (Complex.I * regMom (triReg N) γ0 1).im = 0 := by
    have hconst : (fun x : ℝ => (regGen (triReg N) x).im) = fun _ => 0 := by
      ext x; exact (regGen_triReg_nonneg_and_zero_iff hN x).1
    have h0' : HasDerivAt (fun x : ℝ => (regGen (triReg N) x).im) 0 γ0 := by
      rw [hconst]; exact hasDerivAt_const γ0 (0 : ℝ)
    exact (him_deriv γ0).unique h0'
  have hM1 : regMom (triReg N) γ0 1 = 0 := by
    have hIM1 : Complex.I * regMom (triReg N) γ0 1 = 0 := by
      apply Complex.ext <;> simp [hre_d0, him_d0]
    exact (mul_eq_zero.mp hIM1).resolve_left Complex.I_ne_zero
  -- Differentiate `sin²(x/2) * Re(F_N(x)) = (1/N) * sin²(N x / 2)` twice at `γ0`
  have hre_d2 : HasDerivAt (fun x : ℝ => (Complex.I * regMom (triReg N) x 1).re)
      (-(regMom (triReg N) γ0 2).re) γ0 := by
    have h : HasDerivAt (fun x : ℝ => (Complex.I * regMom (triReg N) x 1).re)
        ((Complex.I * (Complex.I * regMom (triReg N) γ0 2)).re) γ0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt γ0 ((hd2 γ0).const_mul Complex.I)
    have hval : (Complex.I * (Complex.I * regMom (triReg N) γ0 2)).re = -(regMom (triReg N) γ0 2).re := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.neg_re]
    rwa [hval] at h
  have hM2_im : (regMom (triReg N) γ0 2).im = 0 := by
    have hconst : (fun x : ℝ => (Complex.I * regMom (triReg N) x 1).im) = fun _ => 0 := by
      ext x
      have hc : (fun y : ℝ => (regGen (triReg N) y).im) = fun _ => 0 := by
        ext y; exact (regGen_triReg_nonneg_and_zero_iff hN y).1
      have h0' : HasDerivAt (fun y : ℝ => (regGen (triReg N) y).im) 0 x := by
        rw [hc]; exact hasDerivAt_const x (0 : ℝ)
      exact (him_deriv x).unique h0'
    have h0'' : HasDerivAt (fun x : ℝ => (Complex.I * regMom (triReg N) x 1).im) 0 γ0 := by
      rw [hconst]; exact hasDerivAt_const γ0 (0 : ℝ)
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt γ0 ((hd2 γ0).const_mul Complex.I)
    have heq := h2.unique h0''
    simp only [Complex.imCLM_apply] at heq
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.neg_im] at heq
    linarith
  -- Compute 1st and 2nd derivatives of `LHS(x) = sin²(x/2) * F_N(x)` and `RHS(x) = (1/N) * sin²(N x / 2)`
  let F : ℝ → ℝ := fun x => (regGen (triReg N) x).re
  let F' : ℝ → ℝ := fun x => (Complex.I * regMom (triReg N) x 1).re
  have hF0 : (regGen (triReg N) γ0).re = 0 := by rw [h0]; rfl
  have hd_sin_sq : ∀ (c x : ℝ), HasDerivAt (fun t : ℝ => Real.sin (c * t) ^ 2)
      (2 * c * Real.sin (c * x) * Real.cos (c * x)) x := fun c x => by
    have h1 : HasDerivAt (fun t : ℝ => c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 := (h1.sin).pow 2
    convert h2 using 1; ring
  have hd_LHS1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.sin (t / 2) ^ 2 * F t)
      (Real.sin (x / 2) * Real.cos (x / 2) * F x + Real.sin (x / 2) ^ 2 * F' x) x := fun x => by
    have hs : HasDerivAt (fun t : ℝ => Real.sin (t / 2) ^ 2) (Real.sin (x / 2) * Real.cos (x / 2)) x := by
      have h := hd_sin_sq (1 / 2) x
      convert h using 1
      · ext t; congr 2; ring
      · ring
    exact hs.mul (hre_deriv x)
  have hd_RHS1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (1 / (N : ℝ)) * Real.sin ((N : ℝ) * t / 2) ^ 2)
      (Real.sin ((N : ℝ) * x / 2) * Real.cos ((N : ℝ) * x / 2)) x := fun x => by
    have hs : HasDerivAt (fun t : ℝ => Real.sin ((N : ℝ) * t / 2) ^ 2)
        ((N : ℝ) * Real.sin ((N : ℝ) * x / 2) * Real.cos ((N : ℝ) * x / 2)) x := by
      have h := hd_sin_sq ((N : ℝ) / 2) x
      convert h using 1
      · ext t; congr 2; ring
      · ring
    have hmul := hs.const_mul (1 / (N : ℝ))
    convert hmul using 1
    have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < N).ne'
    field_simp [hNne]
  have hderiv_eq : (fun x : ℝ => Real.sin (x / 2) * Real.cos (x / 2) * F x + Real.sin (x / 2) ^ 2 * F' x) =
      fun x : ℝ => Real.sin ((N : ℝ) * x / 2) * Real.cos ((N : ℝ) * x / 2) := by
    ext x
    have hfun : (fun t : ℝ => Real.sin (t / 2) ^ 2 * F t) =
        fun t : ℝ => (1 / (N : ℝ)) * Real.sin ((N : ℝ) * t / 2) ^ 2 := by
      ext t; exact sin_sq_mul_regGen_triReg hN t
    exact (hd_LHS1 x).unique (hfun ▸ hd_RHS1 x)
  -- Differentiate `hderiv_eq` once more at `γ0`
  have hd_LHS2 : HasDerivAt
      (fun x : ℝ => Real.sin (x / 2) * Real.cos (x / 2) * F x + Real.sin (x / 2) ^ 2 * F' x)
      (Real.sin (γ0 / 2) ^ 2 * (-(regMom (triReg N) γ0 2).re)) γ0 := by
    have hsc : HasDerivAt (fun x : ℝ => Real.sin (x / 2) * Real.cos (x / 2))
        ((1 / 2) * (Real.cos (γ0 / 2) ^ 2 - Real.sin (γ0 / 2) ^ 2)) γ0 := by
      have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) γ0 := by
        simpa using (hasDerivAt_id γ0).div_const 2
      have h := hlin.sin.mul hlin.cos
      convert h using 1; ring
    have hs2 : HasDerivAt (fun x : ℝ => Real.sin (x / 2) ^ 2)
        (Real.sin (γ0 / 2) * Real.cos (γ0 / 2)) γ0 := by
      have hlin : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) γ0 := by
        simpa using (hasDerivAt_id γ0).div_const 2
      convert hlin.sin.pow 2 using 1; ring
    have htot := (hsc.mul (hre_deriv γ0)).add (hs2.mul hre_d2)
    convert htot using 1
    rw [hF0, hre_d0]; ring
  have hd_RHS2 : HasDerivAt (fun x : ℝ => Real.sin ((N : ℝ) * x / 2) * Real.cos ((N : ℝ) * x / 2))
      ((N : ℝ) / 2) γ0 := by
    have hlin : HasDerivAt (fun x : ℝ => (N : ℝ) * x / 2) ((N : ℝ) / 2) γ0 := by
      have h := ((hasDerivAt_id γ0).const_mul (N : ℝ)).div_const 2
      simpa using h
    have h := hlin.sin.mul hlin.cos
    have harg : (N : ℝ) * γ0 / 2 = (m : ℝ) * Real.pi := by linarith [hm]
    have hsin0 : Real.sin ((N : ℝ) * γ0 / 2) = 0 := by rw [harg, Real.sin_int_mul_pi]
    have hcos_sq : Real.cos ((N : ℝ) * γ0 / 2) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq ((N : ℝ) * γ0 / 2); rw [hsin0] at this; linarith
    have hval : Real.cos ((N : ℝ) * γ0 / 2) * ((N : ℝ) / 2) * Real.cos ((N : ℝ) * γ0 / 2) +
        Real.sin ((N : ℝ) * γ0 / 2) * (-Real.sin ((N : ℝ) * γ0 / 2) * ((N : ℝ) / 2)) = (N : ℝ) / 2 := by
      rw [hsin0]; nlinarith [hcos_sq]
    rwa [hval] at h
  have h2eq : Real.sin (γ0 / 2) ^ 2 * (-(regMom (triReg N) γ0 2).re) = (N : ℝ) / 2 :=
    hd_LHS2.unique (hderiv_eq ▸ hd_RHS2)
  have hM2_re : (regMom (triReg N) γ0 2).re = -((N : ℝ) / (2 * Real.sin (γ0 / 2) ^ 2)) := by
    have hsin2 : Real.sin (γ0 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hsin_ne
    field_simp [hsin2]
    linarith
  have hM2_eq : regMom (triReg N) γ0 2 = -((N : ℂ) / (2 * (Real.sin (γ0 / 2) : ℂ) ^ 2)) := by
    apply Complex.ext
    · rw [hM2_re]; norm_cast
    · rw [hM2_im]
      have hC : -((N : ℂ) / (2 * (Real.sin (γ0 / 2) : ℂ) ^ 2)) =
          ((-( (N : ℝ) / (2 * Real.sin (γ0 / 2) ^ 2)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hC, Complex.ofReal_im]
  have hM2_ne : regMom (triReg N) γ0 2 ≠ 0 := by
    rw [hM2_eq, neg_ne_zero]
    refine div_ne_zero (by exact_mod_cast (by omega : 0 < N).ne') ?_
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (by exact_mod_cast hsin_ne))
  exact ⟨hM1, hM2_eq, hM2_ne⟩

/-- Nonnegativity of `sharpReg N`. -/
lemma sharpReg_nonneg (N : ℕ) (q : ℤ) : 0 ≤ sharpReg N q := by
  unfold sharpReg; split_ifs <;> norm_num

/-- Summability of `sharpReg N`. -/
lemma sharpReg_summable (N : ℕ) : Summable (sharpReg N) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun q hq => by
    have hnot : ¬ |q| ≤ (N : ℤ) := fun h => hq (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [sharpReg, hnot]

/-- Finite second moment of `sharpReg N`. -/
lemma sharpReg_summable_sq (N : ℕ) : Summable (fun q : ℤ => sharpReg N q * (q : ℝ) ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun q hq => by
    have hnot : ¬ |q| ≤ (N : ℤ) := fun h => hq (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [sharpReg, hnot]

/-- `regGen (sharpReg N) γ` coincides with `T001_164.dirichletKernel N γ`. -/
lemma regGen_sharpReg_eq_dirichlet (N : ℕ) (γ : ℝ) :
    regGen (sharpReg N) γ = dirichletKernel N γ := by
  unfold regGen dirichletKernel
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have habs : |q| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hq)
    simp [sharpReg, habs]
  · intro q hq
    have hnot : ¬ |q| ≤ (N : ℤ) := fun h => hq (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [sharpReg, hnot]

/-- `regMom (sharpReg N) γ 1` coincides with `T001_164.dirichletMom1 N γ`. -/
lemma regMom1_sharpReg_eq (N : ℕ) (γ : ℝ) :
    regMom (sharpReg N) γ 1 = dirichletMom1 N γ := by
  unfold regMom dirichletMom1
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have habs : |q| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hq)
    simp [sharpReg, habs]
  · intro q hq
    have hnot : ¬ |q| ≤ (N : ℤ) := fun h => hq (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [sharpReg, hnot]

/-- `regMom (sharpReg N) γ 2` coincides with `T001_164.dirichletMom2 N γ`. -/
lemma regMom2_sharpReg_eq (N : ℕ) (γ : ℝ) :
    regMom (sharpReg N) γ 2 = dirichletMom2 N γ := by
  unfold regMom dirichletMom2
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) (N : ℤ))]
  · refine Finset.sum_congr rfl fun q hq => ?_
    have habs : |q| ≤ (N : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hq)
    simp [sharpReg, habs]
  · intro q hq
    have hnot : ¬ |q| ≤ (N : ℤ) := fun h => hq (Finset.mem_Icc.mpr (abs_le.mp h))
    simp [sharpReg, hnot]

/-- **Sharp / Dirichlet regulator exact zero-set characterization (`N : ℕ`):**
`regGen (sharpReg N) γ = 0 ↔ (∃ m : ℤ, ((2 * N + 1 : ℕ) : ℝ) * γ = 2 * Real.pi * (m : ℝ)) ∧ ¬ (∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ))`. -/
theorem regGen_sharpReg_zero_iff (N : ℕ) (γ : ℝ) :
    regGen (sharpReg N) γ = 0 ↔
      (∃ m : ℤ, ((2 * N + 1 : ℕ) : ℝ) * γ = 2 * Real.pi * (m : ℝ)) ∧
      ¬ (∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ)) := by
  rw [regGen_sharpReg_eq_dirichlet]
  have htrig := sin_mul_dirichletKernel N γ
  constructor
  · intro h0
    have hnotint : ¬ ∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ) := by
      rintro ⟨k, rfl⟩
      unfold dirichletKernel at h0
      have hexp : ∀ q : ℤ, Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (q : ℂ)) = 1 := by
        intro q
        rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (q : ℂ) =
          (((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
          cexp_int_mul_two_pi_I]
      simp_rw [hexp] at h0
      simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one] at h0
      have hpos : (0 : ℤ) < (N : ℤ) + 1 - -(N : ℤ) := by omega
      have hcard_ne : (((N : ℤ) + 1 - -(N : ℤ)).toNat : ℂ) ≠ 0 := by
        exact_mod_cast (show 0 < ((N : ℤ) + 1 - -(N : ℤ)).toNat by omega).ne'
      exact hcard_ne h0
    rw [h0, mul_zero] at htrig
    have hsin0 : Real.sin (((N : ℝ) + 1 / 2) * γ) = 0 := Complex.ofReal_injective htrig.symm
    rw [Real.sin_eq_zero_iff] at hsin0
    obtain ⟨m, hm⟩ := hsin0
    exact ⟨⟨m, by push_cast; linarith⟩, hnotint⟩
  · rintro ⟨⟨m, hm⟩, hnotint⟩
    have hsin_ne : (Real.sin (γ / 2) : ℂ) ≠ 0 := by
      intro hs
      have hsr : Real.sin (γ / 2) = 0 := Complex.ofReal_injective hs
      rw [Real.sin_eq_zero_iff] at hsr
      obtain ⟨k, hk⟩ := hsr
      exact hnotint ⟨k, by linarith⟩
    have hsinN : Real.sin (((N : ℝ) + 1 / 2) * γ) = 0 := by
      have harg : ((N : ℝ) + 1 / 2) * γ = (m : ℝ) * Real.pi := by push_cast at hm; linarith
      rw [harg, Real.sin_int_mul_pi]
    rw [hsinN, Complex.ofReal_zero] at htrig
    exact (mul_eq_zero.mp htrig).resolve_left hsin_ne

/-- **Every zero of `regGen (sharpReg N)` has exact order 1 (`M_1 ≠ 0, M_2 ≠ 0, M_1 / M_2 = -i tan(γ / 2)`):**
valid for every `N : ℕ` and every `γ0 : ℝ` with `regGen (sharpReg N) γ0 = 0`. -/
theorem regGen_sharpReg_order1_at_zero (N : ℕ) {γ0 : ℝ}
    (h0 : regGen (sharpReg N) γ0 = 0) :
    1 ≤ N ∧
    regMom (sharpReg N) γ0 1 ≠ 0 ∧
    regMom (sharpReg N) γ0 2 ≠ 0 ∧
    regMom (sharpReg N) γ0 1 / regMom (sharpReg N) γ0 2 = -Complex.I * (Real.tan (γ0 / 2) : ℂ) := by
  obtain ⟨⟨m, hm⟩, hnotint⟩ := (regGen_sharpReg_zero_iff N γ0).mp h0
  have hN : 1 ≤ N := by
    by_contra hlt
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.mul_zero, zero_add, Nat.cast_one, one_mul] at hm
    exact hnotint ⟨m, hm⟩
  -- Reduce `m` modulo `2 * N + 1` to get `k ∈ {1, ..., 2 * N}` with `γ0 = θ_k + 2 π j`
  let Q : ℤ := (2 * N + 1 : ℕ)
  have hQpos : (0 : ℤ) < Q := by dsimp only [Q]; omega
  let rZ : ℤ := m % Q
  let jZ : ℤ := m / Q
  have hdiv : m = Q * jZ + rZ := (Int.mul_ediv_add_emod m Q).symm
  have hr_ge : 0 ≤ rZ := Int.emod_nonneg m hQpos.ne'
  have hr_lt : rZ < Q := Int.emod_lt_of_pos m hQpos
  have hr_ne0 : rZ ≠ 0 := by
    intro hr0
    have hm' : m = Q * jZ := by linarith
    have hγ : γ0 = 2 * Real.pi * (jZ : ℝ) := by
      have hQne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < 2 * N + 1).ne'
      have hhm : ((2 * N + 1 : ℕ) : ℝ) * γ0 = ((2 * N + 1 : ℕ) : ℝ) * (2 * Real.pi * (jZ : ℝ)) := by
        rw [hm, hm']; dsimp only [Q]; push_cast; ring
      exact mul_left_cancel₀ hQne hhm
    exact hnotint ⟨jZ, hγ⟩
  lift rZ to ℕ using hr_ge with k
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 2 * N := by dsimp only [Q] at hr_lt; omega
  let θk : ℝ := 2 * Real.pi * (k : ℝ) / (2 * (N : ℝ) + 1)
  have hshift : γ0 = θk + 2 * Real.pi * (jZ : ℝ) := by
    have hQne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [θk]
    have hhm : (2 * (N : ℝ) + 1) * γ0 = 2 * Real.pi * ((2 * (N : ℝ) + 1) * (jZ : ℝ) + (k : ℝ)) := by
      have hmR : (m : ℝ) = (2 * (N : ℝ) + 1) * (jZ : ℝ) + (k : ℝ) := by
        dsimp only [Q] at hdiv; exact_mod_cast hdiv
      rw [← hmR]; push_cast at hm; linarith
    field_simp [hQne] at hhm ⊢; linarith
  have hper_mom : ∀ d : ℕ, regMom (sharpReg N) γ0 d = regMom (sharpReg N) θk d := by
    intro d; unfold regMom
    refine tsum_congr fun q => ?_
    congr 1
    rw [hshift, show Complex.I * (((θk + 2 * Real.pi * (jZ : ℝ) : ℝ) : ℂ)) * (q : ℂ) =
      Complex.I * (θk : ℂ) * (q : ℂ) + (((jZ * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by push_cast; ring,
      Complex.exp_add, cexp_int_mul_two_pi_I, mul_one]
  have htan : Real.tan (γ0 / 2) = Real.tan (θk / 2) := by
    rw [hshift, show (θk + 2 * Real.pi * (jZ : ℝ)) / 2 = θk / 2 + (jZ : ℝ) * Real.pi by ring,
      Real.tan_add_int_mul_pi]
  obtain ⟨_, hD2_ne, hratio⟩ := dirichlet_at_root hN hk1 hk2
  rw [hper_mom 1, hper_mom 2, regMom1_sharpReg_eq, regMom2_sharpReg_eq, htan]
  have htan_ne : Real.tan (θk / 2) ≠ 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlo : 0 < θk / 2 := by dsimp only [θk]; positivity
    have hhi : θk / 2 < Real.pi := by
      dsimp only [θk]; rw [div_div, div_lt_iff₀ (by positivity)]
      have : (k : ℝ) < 2 * (N : ℝ) + 1 := by exact_mod_cast (by omega : k < 2 * N + 1)
      nlinarith [Real.pi_pos]
    have hsin : 0 < Real.sin (θk / 2) := Real.sin_pos_of_pos_of_lt_pi hlo hhi
    have hcos_ne : Real.cos (θk / 2) ≠ 0 := by
      intro hc
      rw [Real.cos_eq_zero_iff] at hc
      obtain ⟨t, ht⟩ := hc
      -- `(2t+1) π / 2 = π k / (2N+1) ⟹ (2t+1)(2N+1) = 2k`, impossible (odd = even)!
      have h1 : (2 * (t : ℝ) + 1) * (2 * (N : ℝ) + 1) * Real.pi = (2 * (k : ℝ)) * Real.pi := by
        dsimp only [θk] at ht
        have hQne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hQne] at ht
        nlinarith [ht]
      have h2 : (2 * (t : ℝ) + 1) * (2 * (N : ℝ) + 1) = 2 * (k : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero h1
      have hZ : (2 * t + 1) * (2 * (N : ℤ) + 1) = 2 * (k : ℤ) := by exact_mod_cast h2
      have hodd : Odd ((2 * t + 1) * (2 * (N : ℤ) + 1)) :=
        (odd_two_mul_add_one t).mul (odd_two_mul_add_one (N : ℤ))
      have heven : Even ((2 * t + 1) * (2 * (N : ℤ) + 1)) := ⟨(k : ℤ), by linarith⟩
      exact (Int.not_even_iff_odd.mpr hodd) heven
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero hsin.ne' hcos_ne
  have hratio' : dirichletMom1 N θk / dirichletMom2 N θk = -Complex.I * (Real.tan (θk / 2) : ℂ) := by
    rw [div_neg] at hratio
    calc dirichletMom1 N θk / dirichletMom2 N θk
        = -( -(dirichletMom1 N θk / dirichletMom2 N θk)) := by ring
      _ = -(Complex.I * (Real.tan (θk / 2) : ℂ)) := by rw [hratio]
      _ = -Complex.I * (Real.tan (θk / 2) : ℂ) := by ring
  have hD1_ne : dirichletMom1 N θk ≠ 0 := by
    intro h1
    rw [h1, zero_div] at hratio'
    have hne : -Complex.I * (Real.tan (θk / 2) : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (by exact_mod_cast htan_ne)
    exact hne hratio'.symm
  exact ⟨hN, hD1_ne, hD2_ne, hratio'⟩

/-! ### General Structural Criteria for `regGen r` -/

/-- Fourier coefficient recovery: for nonnegative summable `r` and any `q : ℤ`,
`(1 / (2 π)) * ∫ γ in (-π)..π, regGen r γ * exp(-i γ q) = (r q : ℂ)`. -/
lemma fourier_coeff_regGen {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) (q : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ γ in (-Real.pi)..Real.pi, regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ)) =
      (r q : ℂ) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let I0 := Set.Ioc (-Real.pi) Real.pi
  let μ0 : Measure ℝ := volume.restrict I0
  rw [intervalIntegral.integral_of_le hpi_le]
  have hf : ∀ n : ℤ, Integrable (fun γ : ℝ =>
      (r n : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ))) μ0 := fun n =>
    (Continuous.integrableOn_Ioc (by fun_prop)).integrable
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hf
    (by
      have hbd : ∀ n : ℤ, ∫ γ, ‖(r n : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
          Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ))‖ ∂μ0 ≤ r n * (2 * Real.pi) := fun n => by
        calc ∫ γ, ‖(r n : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
              Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ))‖ ∂μ0
            ≤ ∫ _γ, r n ∂μ0 := by
              refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun γ => ?_)
              dsimp only
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn n),
                show Complex.I * (γ : ℂ) * (n : ℂ) = Complex.I * ((γ * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
                norm_exp_I_mul_real, mul_one,
                show -Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((-(γ * (q : ℝ)) : ℝ) : ℂ) by push_cast; ring,
                norm_exp_I_mul_real, mul_one]
          _ = r n * (2 * Real.pi) := by
              rw [MeasureTheory.integral_const, smul_eq_mul]
              have hmeas : μ0.real Set.univ = 2 * Real.pi := by
                simp only [μ0, I0, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
                rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
              rw [hmeas]; ring
      exact (hr_sum.mul_right (2 * Real.pi)).of_nonneg_of_le
        (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) hbd)
  have hrew : (∫ γ in I0, regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ))) =
      ∫ γ, ∑' n : ℤ, (r n : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ)) ∂μ0 := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
    dsimp only
    unfold regGen; rw [← tsum_mul_right]
  rw [show (∫ γ in Set.Ioc (-Real.pi) Real.pi, regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ))) =
      ∫ γ in I0, regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ)) from rfl, hrew, ← hswap]
  have horth : ∀ n : ℤ, (∫ γ, (r n : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
      Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ)) ∂μ0) =
      if n = q then (r q : ℂ) * (2 * (Real.pi : ℂ)) else 0 := by
    intro n
    have hcomb : (fun γ : ℝ => (r n : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        Complex.exp (-Complex.I * (γ : ℂ) * (q : ℂ))) =
        fun γ : ℝ => (r n : ℂ) * Complex.exp (Complex.I * (((n - q : ℤ) : ℂ)) * (γ : ℂ)) := by
      ext γ; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcomb, MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hpi_le]
    split_ifs with hnq
    · subst hnq
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const]
      rw [Complex.real_smul]; push_cast; ring
    · have hne : ((n - q : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hnq
      have hI_ne : Complex.I * ((n - q : ℤ) : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hne
      have hd : ∀ t : ℝ, HasDerivAt
          (fun γ : ℝ => Complex.exp (Complex.I * ((n - q : ℤ) : ℂ) * (γ : ℂ)) /
            (Complex.I * ((n - q : ℤ) : ℂ)))
          (Complex.exp (Complex.I * ((n - q : ℤ) : ℂ) * (t : ℂ))) t := fun t => by
        have hlin : HasDerivAt (fun γ : ℝ => Complex.I * ((n - q : ℤ) : ℂ) * (γ : ℂ))
            (Complex.I * ((n - q : ℤ) : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * ((n - q : ℤ) : ℂ))
        have h := hlin.cexp.div_const (Complex.I * ((n - q : ℤ) : ℂ))
        convert h using 1; field_simp [hI_ne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (Continuous.intervalIntegrable (by fun_prop) (-Real.pi) Real.pi)]
      have heq_end : Complex.exp (Complex.I * ((n - q : ℤ) : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * ((n - q : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
        have hdiff : Complex.I * ((n - q : ℤ) : ℂ) * (Real.pi : ℂ) =
            Complex.I * ((n - q : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ) +
              ((n - q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [hdiff, Complex.exp_add, cexp_int_mul_two_pi_I, mul_one]
      rw [heq_end, sub_self, mul_zero]
  simp_rw [horth]
  rw [tsum_ite_eq]
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hpiC]

/-- **Reality of `regGen r` is equivalent to evenness of `r`** (for nonnegative summable `r`). -/
theorem regGen_real_iff_even {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) :
    (∀ γ : ℝ, (regGen r γ).im = 0) ↔ (∀ q : ℤ, r (-q) = r q) := by
  constructor
  · intro hreal q
    have hcoeff : ∀ n : ℤ,
        r n = (1 / (2 * Real.pi)) * ∫ γ in (-Real.pi)..Real.pi, (regGen r γ).re * Real.cos (γ * (n : ℝ)) := by
      intro n
      have hf := congrArg Complex.re (fourier_coeff_regGen hr_nn hr_sum n)
      rw [Complex.ofReal_re] at hf
      rw [← hf]
      have h1 : (1 / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by push_cast; rfl
      rw [h1, Complex.re_ofReal_mul]
      congr 1
      have hcont : Continuous (regGen r) := continuous_regGen hr_nn hr_sum
      have hre_int : (∫ γ in (-Real.pi)..Real.pi,
          regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * (n : ℂ))).re =
          ∫ γ in (-Real.pi)..Real.pi,
            (regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * (n : ℂ))).re := by
        have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
        rw [intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_of_le hpi_le]
        exact (Complex.reCLM.integral_comp_comm
          ((Continuous.integrableOn_Ioc (by fun_prop)).integrable)).symm
      rw [hre_int]
      refine intervalIntegral.integral_congr fun γ _ => ?_
      have hrg : regGen r γ = ((regGen r γ).re : ℂ) := by
        apply Complex.ext <;> simp [hreal γ]
      conv_lhs => rw [hrg]
      rw [Complex.re_ofReal_mul,
        show -Complex.I * (γ : ℂ) * (n : ℂ) = ((-(γ * (n : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
        ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero, Real.cos_neg]
    rw [hcoeff (-q), hcoeff q]
    apply congrArg ((1 / (2 * Real.pi)) * ·)
    refine intervalIntegral.integral_congr fun γ _ => ?_
    rw [Int.cast_neg, mul_neg, Real.cos_neg]
  · intro heven γ
    have hsumC : Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
      refine Summable.of_norm_bounded hr_sum fun q => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
    have him : (regGen r γ).im = ∑' q : ℤ, r q * Real.sin (γ * (q : ℝ)) := by
      unfold regGen
      rw [Complex.im_tsum hsumC]
      refine tsum_congr fun q => ?_
      rw [Complex.im_ofReal_mul, show Complex.I * (γ : ℂ) * (q : ℂ) = ((γ * (q : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.add_im, ← Complex.ofReal_cos, Complex.ofReal_im,
        ← Complex.ofReal_sin, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [him]
    have hs_sin : Summable (fun q : ℤ => r q * Real.sin (γ * (q : ℝ))) := by
      refine Summable.of_norm_bounded hr_sum fun q => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr_nn q)]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (hr_nn q)
    rw [tsum_int_split_real hs_sin]
    simp only [Int.cast_zero, mul_zero, Real.sin_zero, zero_add]
    have hcancel : (∑' n : ℕ, r (-((n + 1 : ℕ) : ℤ)) * Real.sin (γ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))) =
        -(∑' n : ℕ, r ((n + 1 : ℕ) : ℤ) * Real.sin (γ * (((n + 1 : ℕ) : ℤ) : ℝ))) := by
      rw [← tsum_neg]
      refine tsum_congr fun n => ?_
      rw [heven ((n + 1 : ℕ) : ℤ), Int.cast_neg, mul_neg, Real.sin_neg, mul_neg]
    rw [hcancel]
    exact add_neg_cancel _

/-- **Bochner / Herglotz characterization of `regGen r ≥ 0`** (for nonnegative summable `r`):
`regGen r γ` is real and nonnegative for all `γ : ℝ` iff `r` is positive-definite on `ℤ`, i.e.,
for every finite `s : Finset ℤ` and `a : ℤ → ℂ`, the Toeplitz quadratic form
`∑ j ∈ s, ∑ k ∈ s, conj(a j) * a k * r(j - k)` is real and `≥ 0`. -/
theorem regGen_nonneg_iff_posDef {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) :
    (∀ γ : ℝ, (regGen r γ).im = 0 ∧ 0 ≤ (regGen r γ).re) ↔
    (∀ (s : Finset ℤ) (a : ℤ → ℂ),
      (∑ j ∈ s, ∑ k ∈ s, starRingEnd ℂ (a j) * a k * (r (j - k) : ℂ)).im = 0 ∧
      0 ≤ (∑ j ∈ s, ∑ k ∈ s, starRingEnd ℂ (a j) * a k * (r (j - k) : ℂ)).re) := by
  constructor
  · intro hR s a
    have hcont : Continuous (regGen r) := continuous_regGen hr_nn hr_sum
    have hrew : (∑ j ∈ s, ∑ k ∈ s, starRingEnd ℂ (a j) * a k * (r (j - k) : ℂ)) =
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ γ in (-Real.pi)..Real.pi,
            regGen r γ * ((‖∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      have hexp : ∀ γ : ℝ,
          regGen r γ * ((‖∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))‖ ^ 2 : ℝ) : ℂ) =
          ∑ j ∈ s, ∑ k ∈ s, starRingEnd ℂ (a j) * a k *
            (regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * ((j - k : ℤ) : ℂ))) := by
        intro γ
        let P : ℂ := ∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))
        have hns : ((‖P‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ P * P := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        have hPc : starRingEnd ℂ P = ∑ j ∈ s, starRingEnd ℂ (a j) * Complex.exp (-Complex.I * (γ : ℂ) * (j : ℂ)) := by
          dsimp only [P]; rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_mul, ← Complex.exp_conj]; congr 2; simp
        change regGen r γ * ((‖P‖ ^ 2 : ℝ) : ℂ) = _
        rw [hns, hPc]
        dsimp only [P]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have he : Complex.exp (-Complex.I * (γ : ℂ) * (j : ℂ)) * Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ)) =
            Complex.exp (-Complex.I * (γ : ℂ) * ((j - k : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        linear_combination (regGen r γ * starRingEnd ℂ (a j) * a k) * he
      simp_rw [hexp]
      rw [intervalIntegral_finset_sum_cont s _ (fun j _ => by fun_prop), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral_finset_sum_cont s _ (fun k _ => by fun_prop), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul]
      have hcomm : (1 / (2 * (Real.pi : ℂ))) * (starRingEnd ℂ (a j) * a k *
            ∫ γ in (-Real.pi)..Real.pi, regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * ((j - k : ℤ) : ℂ))) =
          starRingEnd ℂ (a j) * a k * ((1 / (2 * (Real.pi : ℂ))) *
            ∫ γ in (-Real.pi)..Real.pi, regGen r γ * Complex.exp (-Complex.I * (γ : ℂ) * ((j - k : ℤ) : ℂ))) := by
        ring
      rw [hcomm, fourier_coeff_regGen hr_nn hr_sum (j - k)]
    rw [hrew]
    have hreal_int : (∫ γ in (-Real.pi)..Real.pi,
        regGen r γ * ((‖∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        (((∫ γ in (-Real.pi)..Real.pi,
          (regGen r γ).re * ‖∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))‖ ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun γ _ => ?_
      have hre : regGen r γ = ((regGen r γ).re : ℂ) := by
        apply Complex.ext <;> simp [(hR γ).1]
      rw [hre]; push_cast; rfl
    rw [hreal_int, show (1 / (2 * (Real.pi : ℂ))) *
        (((∫ γ in (-Real.pi)..Real.pi,
          (regGen r γ).re * ‖∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))‖ ^ 2) : ℝ) : ℂ) =
        (((1 / (2 * Real.pi)) *
          ∫ γ in (-Real.pi)..Real.pi,
            (regGen r γ).re * ‖∑ j ∈ s, a j * Complex.exp (Complex.I * (γ : ℂ) * (j : ℂ))‖ ^ 2 : ℝ) : ℂ) by
      push_cast; rfl]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    refine mul_nonneg (by positivity) ?_
    exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun γ _ =>
      mul_nonneg (hR γ).2 (sq_nonneg _)
  · intro hpd γ
    -- Fejér test vector on `j ∈ {0, ..., M-1}` with `a j = exp(-i γ j)` gives `M * ∑_{|q|<M} (1 - |q|/M) r(q) e^{i γ q} ≥ 0`
    have hfejer_nn : ∀ M : ℕ, 1 ≤ M →
        (∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))).im = 0 ∧
        0 ≤ (∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))).re := by
      intro M hM
      let sM : Finset ℤ := (Finset.range M).image (fun k : ℕ => (k : ℤ))
      let aM : ℤ → ℂ := fun j => Complex.exp (-Complex.I * (γ : ℂ) * (j : ℂ))
      have hqform := hpd sM aM
      have hrew : (∑ j ∈ sM, ∑ k ∈ sM, starRingEnd ℂ (aM j) * aM k * (r (j - k) : ℂ)) =
          (M : ℂ) * ∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
        have h1 : (∑ j ∈ sM, ∑ k ∈ sM, starRingEnd ℂ (aM j) * aM k * (r (j - k) : ℂ)) =
            ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
              (r ((j : ℤ) - (k : ℤ)) : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * ((j : ℤ) - (k : ℤ) : ℂ)) := by
          dsimp only [sM]
          rw [Finset.sum_image (fun _ _ _ _ h => Int.natCast_inj.mp h)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_image (fun _ _ _ _ h => Int.natCast_inj.mp h)]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [aM]
          rw [← Complex.exp_conj, show starRingEnd ℂ (-Complex.I * (γ : ℂ) * ((j : ℤ) : ℂ)) =
            Complex.I * (γ : ℂ) * ((j : ℤ) : ℂ) by simp, ← Complex.exp_add]
          have harg : Complex.I * (γ : ℂ) * ((j : ℤ) : ℂ) + -Complex.I * (γ : ℂ) * ((k : ℤ) : ℂ) =
              Complex.I * (γ : ℂ) * ((j : ℤ) - (k : ℤ) : ℂ) := by push_cast; ring
          rw [harg]; ring
        rw [h1, ← Finset.sum_product']
        have hmap : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
            ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ) := fun p hp => by
          simp only [Finset.mem_product, Finset.mem_range] at hp
          simp only [Finset.mem_Ioo]; omega
        rw [← Finset.sum_fiberwise_of_maps_to hmap]
        rw [tsum_eq_sum (s := Finset.Ioo (-(M : ℤ)) (M : ℤ)) fun q hq => by
          have h0 : triReg M q = 0 := triReg_eq_zero_of_ge hM (by
            simp only [Finset.mem_Ioo] at hq; rw [le_abs]; omega)
          simp [h0]]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [Finset.sum_congr rfl (fun p hp => by
          simp only [Finset.mem_filter] at hp
          rw [show ((p.1 : ℤ) : ℂ) - ((p.2 : ℤ) : ℂ) = (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) by push_cast; rfl,
            hp.2])]
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.range M ×ˢ Finset.range M).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = q).card =
            M - q.natAbs := by
          simp only [Finset.mem_Ioo] at hq
          rcases le_or_gt 0 q with hq0 | hq0
          · lift q to ℕ using hq0
            have hbij : ((Finset.range M ×ˢ Finset.range M).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = (q : ℤ)) =
                (Finset.range (M - q)).image (fun k => (k + q, k)) := by
              ext ⟨j, k⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
              constructor
              · intro ⟨⟨hj, hk⟩, hdiff⟩; exact ⟨k, by omega, by omega, rfl⟩
              · rintro ⟨k', hk', rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
            rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range,
              Int.natAbs_natCast]
          · obtain ⟨d, hd⟩ : ∃ d : ℕ, -q = (d : ℤ) := ⟨(-q).toNat, by omega⟩
            have hbij : ((Finset.range M ×ˢ Finset.range M).filter fun p => (p.1 : ℤ) - (p.2 : ℤ) = q) =
                (Finset.range (M - d)).image (fun j => (j, j + d)) := by
              ext ⟨j, k⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image, Prod.mk.injEq]
              constructor
              · intro ⟨⟨hj, hk⟩, hdiff⟩; exact ⟨j, by omega, rfl, by omega⟩
              · rintro ⟨j', hj', rfl, rfl⟩; exact ⟨⟨by omega, by omega⟩, by omega⟩
            have hna : q.natAbs = d := by omega
            rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range, hna]
        rw [hcard]
        have hlt : |q| < (M : ℤ) := by simp only [Finset.mem_Ioo] at hq; rw [abs_lt]; exact hq
        rw [triReg_eq_of_lt hM hlt]
        have hna_le : q.natAbs ≤ M := by simp only [Finset.mem_Ioo] at hq; omega
        have habs : |(q : ℝ)| = (q.natAbs : ℝ) := by
          rcases Int.natAbs_eq q with h | h
          · conv_lhs => rw [h]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
          · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < M).ne'
        rw [habs, Nat.cast_sub hna_le]; push_cast; field_simp [hMC]
      rw [hrew] at hqform
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [show ((M : ℂ) * ∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) =
        (((M : ℝ) : ℂ)) * ∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) by
        push_cast; rfl, Complex.im_ofReal_mul, Complex.re_ofReal_mul] at hqform
      exact ⟨(mul_eq_zero.mp hqform.1).resolve_left hMpos.ne', nonneg_of_mul_nonneg_right hqform.2 hMpos⟩
    -- Take `M → ∞` by Dominated Convergence (`0 ≤ triReg M q ≤ 1`, `triReg M q → 1`)
    have htend : Tendsto (fun M : ℕ =>
        ∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)))
        atTop (𝓝 (regGen r γ)) := by
      unfold regGen
      refine tendsto_tsum_of_dominated_convergence hr_sum (fun q => ?_) ?_
      · have htri1 : Tendsto (fun M : ℕ => (triReg M q : ℂ)) atTop (𝓝 1) := by
          have hreal : Tendsto (fun M : ℕ => triReg M q) atTop (𝓝 1) := by
            have h0 : Tendsto (fun M : ℕ => 1 - |(q : ℝ)| / (M : ℝ)) atTop (𝓝 1) := by
              have hdiv : Tendsto (fun M : ℕ => |(q : ℝ)| / (M : ℝ)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
              have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
              rwa [sub_zero] at hsub
            refine h0.congr' ?_
            filter_upwards [eventually_gt_atTop q.natAbs] with M hM
            have hlt : |q| < (M : ℤ) := by
              rw [abs_lt]; rcases Int.natAbs_eq q with h | h <;> omega
            exact (triReg_eq_of_lt (by omega) hlt).symm
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hreal
        have hmul := (htri1.mul_const ((r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))))
        rw [one_mul] at hmul
        exact hmul.congr fun M => by ring
      · filter_upwards [eventually_ge_atTop 1] with M hM q
        have hle1 : triReg M q ≤ 1 := by
          unfold triReg
          refine max_le zero_le_one ?_
          have : 0 ≤ |(q : ℝ)| / (M : ℝ) := by positivity
          linarith
        rw [norm_mul, show ((triReg M q * r q : ℂ)) = (((triReg M q * r q : ℝ) : ℂ)) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (triReg_nonneg M q) (hr_nn q)),
          show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one]
        simpa using mul_le_mul_of_nonneg_right hle1 (hr_nn q)
    have him0 : (regGen r γ).im = 0 := by
      have h := Complex.continuous_im.continuousAt.tendsto.comp htend
      have hconst : Tendsto (fun M : ℕ =>
          (∑' q : ℤ, (triReg M q * r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))).im)
          atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with M hM
          exact (hfejer_nn M hM).1.symm)
      exact tendsto_nhds_unique h hconst
    have hre_nn : 0 ≤ (regGen r γ).re := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp htend
      exact ge_of_tendsto h (by
        filter_upwards [eventually_ge_atTop 1] with M hM
        exact (hfejer_nn M hM).2)
    exact ⟨him0, hre_nn⟩

/-- **Pointwise positivity of `regGen r` implies uniform positive lower bound** (compactness of
`[-π, π]` + `2π`-periodicity + continuity, for nonnegative summable `r`). -/
theorem regGen_pos_iff_uniform_pos {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r) :
    (∀ γ : ℝ, (regGen r γ).im = 0 ∧ 0 < (regGen r γ).re) ↔
    (∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ, (regGen r γ).im = 0 ∧ ε ≤ (regGen r γ).re) := by
  constructor
  · intro hpos
    have hcont : Continuous (fun γ => (regGen r γ).re) :=
      Complex.continuous_re.comp (continuous_regGen hr_nn hr_sum)
    have hne : (Set.Icc (-Real.pi) Real.pi).Nonempty := ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨γ0, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
    refine ⟨(regGen r γ0).re, (hpos γ0).2, fun γ => ⟨(hpos γ).1, ?_⟩⟩
    obtain ⟨k, hk⟩ := wrap_sub_eq_int_mul γ
    have hper : regGen r γ = regGen r (wrap γ) := by
      unfold regGen
      refine tsum_congr fun q => ?_
      congr 1
      have heq : γ = wrap γ + 2 * Real.pi * (k : ℝ) := by linarith
      conv_lhs => rw [heq]
      rw [show Complex.I * (((wrap γ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) * (q : ℂ) =
        Complex.I * (wrap γ : ℂ) * (q : ℂ) + (((k * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) by
        push_cast; ring, Complex.exp_add, cexp_int_mul_two_pi_I, mul_one]
    rw [hper]
    exact hmin ⟨(wrap_gt_neg_pi γ).le, wrap_le_pi γ⟩
  · rintro ⟨ε, hε, hle⟩ γ
    exact ⟨(hle γ).1, lt_of_lt_of_le hε (hle γ).2⟩

/-- **Strict diagonal dominance at ANY single charge `q0 : ℤ` implies `regGen r γ ≠ 0` everywhere**
(for nonnegative summable `r`, including asymmetric regulators whose `regGen` is non-real). -/
theorem regGen_ne_zero_of_diag_dom {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    (q0 : ℤ) (hdom : (∑' q : ℤ, if q = q0 then 0 else r q) < r q0) (γ : ℝ) :
    regGen r γ ≠ 0 := by
  intro h0
  let f : ℤ → ℂ := fun q => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))
  have hf_sum : Summable f := Summable.of_norm_bounded hr_sum fun q => by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
      show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  let g : ℤ → ℂ := fun q => if q = q0 then 0 else f q
  have hg_sum : Summable g := Summable.of_norm_bounded hr_sum fun q => by
    dsimp only [g, f]; split_ifs
    · rw [norm_zero]; exact hr_nn q
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
  have hsingle : Summable (fun q : ℤ => if q = q0 then f q else 0) :=
    summable_of_ne_finset_zero (s := ({q0} : Finset ℤ)) fun q hq => by
      have : q ≠ q0 := by simpa using hq
      simp [this]
  have hadd : (∑' q : ℤ, f q) = f q0 + ∑' q : ℤ, g q := by
    have hsplit : f = fun q => (if q = q0 then f q else 0) + g q := by
      ext q; dsimp only [g]; split_ifs <;> simp
    conv_lhs => rw [hsplit]
    rw [hsingle.tsum_add hg_sum, tsum_ite_eq]
  have hfq0_eq : f q0 = -(∑' q : ℤ, g q) := by
    have : f q0 + ∑' q : ℤ, g q = 0 := hadd.symm.trans h0
    exact eq_neg_of_add_eq_zero_left this
  have hnorm_fq0 : ‖f q0‖ = r q0 := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q0),
      show Complex.I * (γ : ℂ) * (q0 : ℂ) = Complex.I * ((γ * (q0 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  have hnorm_g : ‖∑' q : ℤ, g q‖ ≤ ∑' q : ℤ, if q = q0 then 0 else r q := by
    have hgn : Summable (fun q : ℤ => ‖g q‖) := hg_sum.norm
    have hr' : Summable (fun q : ℤ => if q = q0 then 0 else r q) :=
      hr_sum.of_nonneg_of_le (fun q => by split_ifs <;> [exact le_rfl; exact hr_nn q])
        (fun q => by split_ifs <;> [exact hr_nn q; exact le_rfl])
    refine (norm_tsum_le_tsum_norm hgn).trans (hgn.tsum_le_tsum (fun q => ?_) hr')
    dsimp only [g, f]; split_ifs
    · rw [norm_zero]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
  have hle : r q0 ≤ ∑' q : ℤ, if q = q0 then 0 else r q := by
    rw [← hnorm_fq0, hfq0_eq, norm_neg]; exact hnorm_g
  linarith

/-- Asymmetric diagonally dominant witness `r(0) = 2, r(1) = 1`: non-even, non-real `regGen`, yet
`regGen r γ ≠ 0` for every `γ : ℝ`. -/
def asymDiagDomReg (q : ℤ) : ℝ :=
  if q = 0 then 2 else if q = 1 then 1 else 0

theorem asym_diag_dom_witness :
    (∀ γ : ℝ, regGen asymDiagDomReg γ ≠ 0) ∧
    (regGen asymDiagDomReg (Real.pi / 2)).im = 1 := by
  have hnn : ∀ q, 0 ≤ asymDiagDomReg q := fun q => by unfold asymDiagDomReg; split_ifs <;> norm_num
  have hsum : Summable asymDiagDomReg :=
    summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [asymDiagDomReg, hq.1, hq.2]
  have hdom : (∑' q : ℤ, if q = 0 then 0 else asymDiagDomReg q) < asymDiagDomReg 0 := by
    rw [tsum_eq_single (1 : ℤ) fun q hq => by
      split_ifs with h0
      · rfl
      · simp [asymDiagDomReg, h0, hq]]
    norm_num [asymDiagDomReg]
  refine ⟨fun γ => regGen_ne_zero_of_diag_dom hnn hsum 0 hdom γ, ?_⟩
  unfold regGen
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [asymDiagDomReg, hq.1, hq.2]]
  rw [Finset.sum_pair (zero_ne_one : (0 : ℤ) ≠ 1)]
  simp only [asymDiagDomReg, ↓reduceIte, one_ne_zero, Int.cast_zero, Int.cast_one, mul_zero,
    Complex.exp_zero, mul_one, Complex.ofReal_ofNat, Complex.ofReal_one, one_mul]
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- Diagonal dominance is NOT necessary for `regGen r ≠ 0`: `geomReg (1 / 2)` fails diagonal
dominance at EVERY `q0 : ℤ`, yet `regGen (geomReg (1 / 2)) γ ≠ 0` for all `γ : ℝ`. -/
theorem diag_dom_not_necessary_witness :
    (∀ γ : ℝ, regGen (geomReg (1 / 2)) γ ≠ 0) ∧
    (∀ q0 : ℤ, geomReg (1 / 2) q0 ≤ ∑' q : ℤ, if q = q0 then 0 else geomReg (1 / 2) q) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨fun γ => (regGen_geomReg_pos h0 h1 γ).2.2.2, ?_⟩
  -- Total sum `∑'_q (1/2)^|q| = 3`, while every single term `geomReg (1/2) q0 ≤ 1`, so remainder `≥ 2 ≥ 1 ≥ r(q0)`
  have htot : (∑' q : ℤ, geomReg (1 / 2) q) = 3 := by
    have h := regGen_geomReg h0 h1 0
    have hrg : regGen (geomReg (1 / 2)) 0 = ((∑' q : ℤ, geomReg (1 / 2) q : ℝ) : ℂ) := by
      unfold regGen; rw [Complex.ofReal_tsum]; refine tsum_congr fun q => by simp
    rw [hrg, Real.cos_zero] at h
    have hR := Complex.ofReal_injective h
    norm_num at hR; exact hR
  intro q0
  have hsum := geomReg_summable h0 h1
  have hrem_sum : Summable (fun q : ℤ => if q = q0 then 0 else geomReg (1 / 2) q) :=
    hsum.of_nonneg_of_le (fun q => by split_ifs <;> [exact le_rfl; exact geomReg_nonneg h0 q])
      (fun q => by split_ifs <;> [exact geomReg_nonneg h0 q; exact le_rfl])
  have hsingle : Summable (fun q : ℤ => if q = q0 then geomReg (1 / 2) q else 0) :=
    summable_of_ne_finset_zero (s := ({q0} : Finset ℤ)) fun q hq => by
      have : q ≠ q0 := by simpa using hq
      simp [this]
  have hadd : (∑' q : ℤ, geomReg (1 / 2) q) =
      geomReg (1 / 2) q0 + ∑' q : ℤ, if q = q0 then 0 else geomReg (1 / 2) q := by
    have hsplit : geomReg (1 / 2) = fun q =>
        (if q = q0 then geomReg (1 / 2) q else 0) + (if q = q0 then 0 else geomReg (1 / 2) q) := by
      ext q; split_ifs <;> simp
    conv_lhs => rw [hsplit]
    rw [hsingle.tsum_add hrem_sum, tsum_ite_eq]
  have hle1 : geomReg (1 / 2) q0 ≤ 1 := by
    unfold geomReg; exact pow_le_one₀ h0 h1.le
  linarith

/-- Bijection `(q, k) ↦ (k, k + q)` on `ℤ × ℤ` used to reindex convolution sums. -/
def shiftPairEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun p => (p.2, p.2 + p.1)
  invFun := fun p => (p.2 - p.1, p.1)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv := fun ⟨_, _⟩ => by simp

/-- **Convolution-square criterion:** for any nonnegative summable `a : ℤ → ℝ`,
`convSq a` is nonnegative and summable, and
`regGen (convSq a) γ = ‖∑'_{k : ℤ} a(k) exp(i γ k)‖²` (hence real and `≥ 0` for all `γ : ℝ`). -/
theorem regGen_convSq {a : ℤ → ℝ} (ha_nn : ∀ k, 0 ≤ a k) (ha_sum : Summable a) (γ : ℝ) :
    (∀ q, 0 ≤ convSq a q) ∧
    Summable (convSq a) ∧
    regGen (convSq a) γ =
      (((‖∑' k : ℤ, (a k : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))‖ ^ 2 : ℝ)) : ℂ) := by
  have hpair : Summable (fun p : ℤ × ℤ => a p.1 * a p.2) := ha_sum.mul_of_nonneg ha_sum ha_nn ha_nn
  have hconv_nn : ∀ q, 0 ≤ convSq a q := fun q =>
    tsum_nonneg fun k => mul_nonneg (ha_nn k) (ha_nn (k + q))
  have hconv_sum : Summable (convSq a) := by
    refine summable_of_sum_le (c := (∑' k : ℤ, a k) * (∑' j : ℤ, a j)) hconv_nn fun s => ?_
    have hrow : ∀ q : ℤ, Summable (fun k : ℤ => a k * a (k + q)) := fun q =>
      (ha_sum.mul_right (∑' j : ℤ, a j)).of_nonneg_of_le (fun k => mul_nonneg (ha_nn k) (ha_nn (k + q)))
        fun k => mul_le_mul_of_nonneg_left (ha_sum.le_tsum (k + q) fun _ _ => ha_nn _) (ha_nn k)
    calc ∑ q ∈ s, convSq a q
        = ∑' k : ℤ, ∑ q ∈ s, a k * a (k + q) := by
            unfold convSq; rw [Summable.tsum_finsetSum (fun q _ => hrow q)]
      _ ≤ ∑' k : ℤ, a k * (∑' j : ℤ, a j) := by
            refine (summable_sum fun q _ => hrow q).tsum_le_tsum (fun k => ?_) (ha_sum.mul_right _)
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (ha_nn k)
            have hinj : Function.Injective (fun q : ℤ => k + q) := fun _ _ h => add_left_cancel h
            rw [← Finset.sum_image (fun _ _ _ _ h => hinj h)]
            exact ha_sum.sum_le_tsum _ fun _ _ => ha_nn _
      _ = (∑' k : ℤ, a k) * (∑' j : ℤ, a j) := tsum_mul_right
  refine ⟨hconv_nn, hconv_sum, ?_⟩
  let A : ℂ := ∑' k : ℤ, (a k : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))
  have hA_sum : Summable (fun k : ℤ => (a k : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))) := by
    refine Summable.of_norm_bounded ha_sum fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nn k),
      show Complex.I * (γ : ℂ) * (k : ℂ) = Complex.I * ((γ * (k : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  have hAc_sum : Summable (fun k : ℤ => (a k : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ))) := by
    refine Summable.of_norm_bounded ha_sum fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nn k),
      show -Complex.I * (γ : ℂ) * (k : ℂ) = Complex.I * ((-(γ * (k : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  have hconj : starRingEnd ℂ A = ∑' k : ℤ, (a k : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ)) := by
    dsimp only [A]; rw [Complex.conj_tsum]
    refine tsum_congr fun k => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2; rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
  have hprod_sum : Summable (fun p : ℤ × ℤ =>
      ((a p.1 : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (p.1 : ℂ))) *
      ((a p.2 : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ)))) := by
    refine Summable.of_norm_bounded hpair fun p => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (ha_nn p.1), Real.norm_of_nonneg (ha_nn p.2),
      show -Complex.I * (γ : ℂ) * (p.1 : ℂ) = Complex.I * ((-(γ * (p.1 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one,
      show Complex.I * (γ : ℂ) * (p.2 : ℂ) = Complex.I * ((γ * (p.2 : ℝ) : ℝ) : ℂ) by push_cast; ring,
      norm_exp_I_mul_real, mul_one]
  have hns : ((‖A‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ A * A := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [show ((‖∑' k : ℤ, (a k : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (k : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ A * A from hns, hconj]
  dsimp only [A]
  rw [tsum_mul_tsum_of_summable_norm hAc_sum.norm hA_sum.norm]
  let F : ℤ × ℤ → ℂ := fun p =>
      ((a p.1 : ℂ) * Complex.exp (-Complex.I * (γ : ℂ) * (p.1 : ℂ))) *
      ((a p.2 : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (p.2 : ℂ)))
  have hre : (∑' p : ℤ × ℤ, F p) = ∑' p : ℤ × ℤ, F (shiftPairEquiv p) :=
    (shiftPairEquiv.tsum_eq F).symm
  have hprod_e : Summable (fun p : ℤ × ℤ => F (shiftPairEquiv p)) :=
    hprod_sum.comp_injective shiftPairEquiv.injective
  change regGen (convSq a) γ = ∑' p : ℤ × ℤ, F p
  rw [hre, hprod_e.tsum_prod]
  unfold regGen convSq
  refine tsum_congr fun q => ?_
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  dsimp only [F, shiftPairEquiv, Equiv.coe_fn_mk]
  have he : Complex.exp (-Complex.I * (γ : ℂ) * (k : ℂ)) *
      Complex.exp (Complex.I * (γ : ℂ) * ((k + q : ℤ) : ℂ)) =
      Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul, ← he]
  ring

/-- **Pólya even-convexity criterion:** if `r : ℤ → [0, ∞)` is summable, even (`r(-q) = r(q)`),
and convex on `ℕ` (`∀ n : ℕ, 0 ≤ r n - 2 * r (n + 1) + r (n + 2)`), then for every `γ : ℝ`,
`regGen r γ` is real and `≥ 0`; moreover, if `0 < r 0 - 2 * r 1 + r 2`, then
`0 < r 0 - 2 * r 1 + r 2 ≤ (regGen r γ).re` (hence `regGen r γ ≠ 0`) for EVERY `γ : ℝ`. -/
theorem polya_even_convex_regGen_nonneg {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q) (hr_sum : Summable r)
    (hr_even : ∀ q, r (-q) = r q)
    (hr_conv : ∀ n : ℕ, 0 ≤ r (n : ℤ) - 2 * r ((n + 1 : ℕ) : ℤ) + r ((n + 2 : ℕ) : ℤ)) (γ : ℝ) :
    (regGen r γ).im = 0 ∧
    (r 0 - 2 * r 1 + r 2) ≤ (regGen r γ).re ∧
    0 ≤ (regGen r γ).re := by
  have him : (regGen r γ).im = 0 := (regGen_real_iff_even hr_nn hr_sum).mpr hr_even γ
  -- Helper: second-difference decomposition of the symmetric partial sum `S_M = ∑_{|q|≤M} r(q) cos(γ q)`
  -- For `M ≥ 1`:
  -- `∑_{|q|≤M} r(q) cos(γ q) = ∑_{N=1}^{M} N * Δ²r(N-1) * F_N(γ) + (M + 1) * (r M - r (M + 1)) * F_{M+1}(γ) + r (M + 1) * D_M(γ)`?
  -- Even simpler: use `∑_{N=1}^{M} N * (r (N-1) - 2 r N + r (N+1)) * F_N(γ) = ∑_{|q|≤M-1} (r q - r M - (M - |q|) * (r M - r (M+1))) cos(γ q)`!
  let c : ℕ → ℝ := fun n => r (n : ℤ) - 2 * r ((n + 1 : ℕ) : ℤ) + r ((n + 2 : ℕ) : ℤ)
  have hc_nn : ∀ n, 0 ≤ c n := hr_conv
  -- Step 1: `r` is nonincreasing on `ℕ` (`r (n+1) ≤ r n`), since `r n → 0` and `Δ r(n) = r n - r (n+1)` is nonincreasing!
  have hr_tend0 : Tendsto (fun n : ℕ => r (n : ℤ)) atTop (𝓝 0) := by
    have h := (hr_sum.comp_injective (fun _ _ h => Int.ofNat.inj h)).tendsto_cofinite_zero
    rwa [Nat.cofinite_eq_atTop] at h
  have hr_anti : ∀ n : ℕ, r ((n + 1 : ℕ) : ℤ) ≤ r (n : ℤ) := by
    intro n
    by_contra hlt
    push Not at hlt
    have hstep : ∀ k : ℕ, r ((n + k + 1 : ℕ) : ℤ) - r ((n + k : ℕ) : ℤ) ≥
        r ((n + 1 : ℕ) : ℤ) - r (n : ℤ) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        have hcm := hr_conv (n + m)
        rw [show n + (m + 1) + 1 = n + m + 2 by omega, show n + (m + 1) = n + m + 1 by omega]
        linarith
    have hgrow : ∀ k : ℕ, r ((n + k : ℕ) : ℤ) ≥ r (n : ℤ) + (k : ℝ) * (r ((n + 1 : ℕ) : ℤ) - r (n : ℤ)) := by
      intro k; induction k with
      | zero => simp
      | succ m ih =>
        have hs := hstep m
        rw [show n + (m + 1) = n + m + 1 by omega, show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; rfl]
        linarith
    have hdiv : Tendsto (fun k : ℕ => r (n : ℤ) + (k : ℝ) * (r ((n + 1 : ℕ) : ℤ) - r (n : ℤ)))
        atTop atTop :=
      tendsto_atTop_add_const_left atTop (r (n : ℤ))
        (tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith))
    have h0' : Tendsto (fun k : ℕ => r ((n + k : ℕ) : ℤ)) atTop (𝓝 0) :=
      hr_tend0.comp (tendsto_add_const_left_nat n)
    have hev1 : ∀ᶠ k : ℕ in atTop, r ((n + k : ℕ) : ℤ) < 1 :=
      h0'.eventually (Iio_mem_nhds zero_lt_one)
    have hev2 : ∀ᶠ k : ℕ in atTop, 1 ≤ r (n : ℤ) + (k : ℝ) * (r ((n + 1 : ℕ) : ℤ) - r (n : ℤ)) :=
      hdiv.eventually_ge_atTop 1
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    linarith [hgrow k]
  have hr_antitone : Antitone (fun n : ℕ => r (n : ℤ)) := antitone_nat_of_succ_le hr_anti
  have htel_coeff : ∀ (M : ℕ) (q : ℤ), |q| < (M : ℤ) →
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) * c n * triReg (n + 1) q) =
        r q - r (M : ℤ) - ((M : ℝ) - |(q : ℝ)|) * (r (M : ℤ) - r ((M + 1 : ℕ) : ℤ)) := by
    intro M q hq
    have hna : q.natAbs < M := by
      rw [abs_lt] at hq; rcases Int.natAbs_eq q with h | h <;> omega
    have hrq : r q = r (q.natAbs : ℤ) := by
      rcases Int.natAbs_eq q with h | h
      · conv_lhs => rw [h]
      · conv_lhs => rw [h]; rw [hr_even]
    have habs : |(q : ℝ)| = (q.natAbs : ℝ) := by
      rcases Int.natAbs_eq q with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [hrq, habs]
    -- Induction on `M` starting at `q.natAbs + 1`
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = q.natAbs + 1 + d := ⟨M - (q.natAbs + 1), by omega⟩
    induction d with
    | zero =>
      rw [Finset.sum_range_succ]
      have hprev : (∑ n ∈ Finset.range q.natAbs, ((n + 1 : ℕ) : ℝ) * c n * triReg (n + 1) q) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hge : ((n + 1 : ℕ) : ℤ) ≤ |q| := by
          simp only [Finset.mem_range] at hn
          rw [le_abs]; rcases Int.natAbs_eq q with h | h <;> omega
        rw [triReg_eq_zero_of_ge (by omega) hge, mul_zero]
      rw [hprev, zero_add]
      have hlt : |q| < ((q.natAbs + 1 : ℕ) : ℤ) := by
        rw [abs_lt]; rcases Int.natAbs_eq q with h | h <;> omega
      rw [triReg_eq_of_lt (by omega) hlt, habs]
      have hne : ((q.natAbs + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [c]; push_cast; field_simp [hne]; ring
    | succ k ih =>
      have hlt_prev : |q| < ((q.natAbs + 1 + k : ℕ) : ℤ) := by
        rw [abs_lt]; rcases Int.natAbs_eq q with h | h <;> omega
      rw [show q.natAbs + 1 + (k + 1) = (q.natAbs + 1 + k) + 1 by omega, Finset.sum_range_succ,
        ih hlt_prev (by omega)]
      have hlt : |q| < ((q.natAbs + 1 + k + 1 : ℕ) : ℤ) := by
        rw [abs_lt]; rcases Int.natAbs_eq q with h | h <;> omega
      rw [triReg_eq_of_lt (by omega) hlt, habs]
      have hne : ((q.natAbs + 1 + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [c]; push_cast; field_simp [hne]; ring
  have hF1 : (regGen (triReg 1) γ).re = 1 := by
    rw [regGen_triReg_eq_fejer le_rfl γ, Complex.ofReal_re]
    simp
  have hsum_lb : ∀ M : ℕ, 1 ≤ M →
      c 0 ≤ ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) * c n * (regGen (triReg (n + 1)) γ).re := by
    intro M hM
    have hmem : (0 : ℕ) ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hnn_term : ∀ n ∈ Finset.range M,
        0 ≤ ((n + 1 : ℕ) : ℝ) * c n * (regGen (triReg (n + 1)) γ).re := fun n _ =>
      mul_nonneg (mul_nonneg (by positivity) (hc_nn n))
        (regGen_triReg_nonneg_and_zero_iff (by omega) γ).2.1
    have hle := Finset.single_le_sum hnn_term hmem
    simpa [hF1] using hle
  have hMrM_tend0 : Tendsto (fun M : ℕ => (M : ℝ) * r (M : ℤ)) atTop (𝓝 0) := by
    have hnat : Summable (fun n : ℕ => r (n : ℤ)) :=
      hr_sum.comp_injective (fun _ _ h => Int.ofNat.inj h)
    have htail : Tendsto (fun N : ℕ => ∑' k : ℕ, r ((N + k : ℕ) : ℤ)) atTop (𝓝 0) := by
      have h := hnat.hasSum.tendsto_sum_nat
      have hsub : Tendsto (fun N : ℕ => (∑' k : ℕ, r (k : ℤ)) - ∑ k ∈ Finset.range N, r (k : ℤ))
          atTop (𝓝 0) := by
        have h1 := (tendsto_const_nhds (x := ∑' k : ℕ, r (k : ℤ))).sub h
        rwa [sub_self] at h1
      refine hsub.congr fun N => ?_
      have heq := hnat.sum_add_tsum_nat_add N
      have hcomm : (∑' k : ℕ, r ((k + N : ℕ) : ℤ)) = ∑' k : ℕ, r ((N + k : ℕ) : ℤ) :=
        tsum_congr fun k => by rw [add_comm]
      linarith
    have htail2 : Tendsto (fun M : ℕ => 3 * ∑' k : ℕ, r ((M / 2 + k : ℕ) : ℤ)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun M : ℕ => M / 2) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
      simpa using (htail.comp hdiv).const_mul 3
    refine squeeze_zero' (Filter.Eventually.of_forall fun M => mul_nonneg (Nat.cast_nonneg _) (hr_nn _))
      ?_ htail2
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM_le : (M : ℝ) ≤ 3 * ((M - M / 2 : ℕ) : ℝ) := by
      have : M ≤ 3 * (M - M / 2) := by omega
      exact_mod_cast this
    have hblock : ((M - M / 2 : ℕ) : ℝ) * r (M : ℤ) ≤
        ∑ k ∈ Finset.range (M - M / 2), r ((M / 2 + k : ℕ) : ℤ) := by
      calc ((M - M / 2 : ℕ) : ℝ) * r (M : ℤ)
          = ∑ _k ∈ Finset.range (M - M / 2), r (M : ℤ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (M - M / 2), r ((M / 2 + k : ℕ) : ℤ) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hle : M / 2 + k ≤ M := by simp only [Finset.mem_range] at hk; omega
              exact hr_antitone hle
    have hsum_le_tsum : (∑ k ∈ Finset.range (M - M / 2), r ((M / 2 + k : ℕ) : ℤ)) ≤
        ∑' k : ℕ, r ((M / 2 + k : ℕ) : ℤ) := by
      have hsh : Summable (fun k : ℕ => r ((M / 2 + k : ℕ) : ℤ)) :=
        ((summable_nat_add_iff (M / 2)).mpr hnat).congr fun k => by rw [add_comm]
      exact hsh.sum_le_tsum (Finset.range (M - M / 2)) fun _ _ => hr_nn _
    calc (M : ℝ) * r (M : ℤ)
        ≤ 3 * ((M - M / 2 : ℕ) : ℝ) * r (M : ℤ) := mul_le_mul_of_nonneg_right hM_le (hr_nn _)
      _ = 3 * (((M - M / 2 : ℕ) : ℝ) * r (M : ℤ)) := by ring
      _ ≤ 3 * ∑' k : ℕ, r ((M / 2 + k : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left (hblock.trans hsum_le_tsum) (by norm_num)
  let wM : ℕ → ℤ → ℝ := fun M q => ∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) * c n * triReg (n + 1) q
  have hwM_nn : ∀ M q, 0 ≤ wM M q := fun M q =>
    Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (by positivity) (hc_nn n)) (triReg_nonneg _ _)
  have hwM_le : ∀ M q, wM M q ≤ r q := fun M q => by
    by_cases hq : |q| < (M : ℤ)
    · rw [show wM M q = _ from htel_coeff M q hq]
      have h1 : 0 ≤ r (M : ℤ) := hr_nn _
      have h2 : 0 ≤ (M : ℝ) - |(q : ℝ)| := by
        have : |(q : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hq.le
        linarith
      have h3 : 0 ≤ r (M : ℤ) - r ((M + 1 : ℕ) : ℤ) := sub_nonneg.mpr (hr_anti M)
      nlinarith
    · have h0 : wM M q = 0 := by
        dsimp only [wM]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hge : ((n + 1 : ℕ) : ℤ) ≤ |q| := by simp only [Finset.mem_range] at hn; omega
        rw [triReg_eq_zero_of_ge (by omega) hge, mul_zero]
      rw [h0]; exact hr_nn q
  have hwM_tend : ∀ q : ℤ, Tendsto (fun M : ℕ => wM M q) atTop (𝓝 (r q)) := fun q => by
    have hdiff : Tendsto (fun M : ℕ => r q - wM M q) atTop (𝓝 0) := by
      have h2 : Tendsto (fun M : ℕ => r (M : ℤ) + (M : ℝ) * r (M : ℤ)) atTop (𝓝 0) := by
        simpa using hr_tend0.add hMrM_tend0
      refine squeeze_zero' (Filter.Eventually.of_forall fun M => sub_nonneg.mpr (hwM_le M q)) ?_ h2
      filter_upwards [eventually_gt_atTop q.natAbs] with M hM
      have hlt : |q| < (M : ℤ) := by
        rw [abs_lt]; rcases Int.natAbs_eq q with h | h <;> omega
      rw [show wM M q = _ from htel_coeff M q hlt]
      have hsub1 : r q - (r q - r (M : ℤ) - ((M : ℝ) - |(q : ℝ)|) * (r (M : ℤ) - r ((M + 1 : ℕ) : ℤ))) =
          r (M : ℤ) + ((M : ℝ) - |(q : ℝ)|) * (r (M : ℤ) - r ((M + 1 : ℕ) : ℤ)) := by ring
      rw [hsub1]
      have hdiff_le : r (M : ℤ) - r ((M + 1 : ℕ) : ℤ) ≤ r (M : ℤ) := by linarith [hr_nn ((M + 1 : ℕ) : ℤ)]
      have hM_sub_nn : 0 ≤ (M : ℝ) - |(q : ℝ)| := by
        have : |(q : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hlt.le
        linarith
      have hM_sub_le : (M : ℝ) - |(q : ℝ)| ≤ (M : ℝ) := by linarith [abs_nonneg (q : ℝ)]
      have hmul : ((M : ℝ) - |(q : ℝ)|) * (r (M : ℤ) - r ((M + 1 : ℕ) : ℤ)) ≤ (M : ℝ) * r (M : ℤ) :=
        mul_le_mul hM_sub_le hdiff_le (sub_nonneg.mpr (hr_anti M)) (Nat.cast_nonneg M)
      linarith
    have h := (tendsto_const_nhds (x := r q)).sub hdiff
    simpa using h
  have hsum_eq : ∀ M : ℕ,
      (∑ n ∈ Finset.range M, ((n + 1 : ℕ) : ℝ) * c n * (regGen (triReg (n + 1)) γ).re) =
      ∑' q : ℤ, wM M q * Real.cos (γ * (q : ℝ)) := by
    intro M
    have hre_tri : ∀ n ∈ Finset.range M, (regGen (triReg (n + 1)) γ).re =
        ∑ q ∈ Finset.Ioo (-(M : ℤ)) (M : ℤ), triReg (n + 1) q * Real.cos (γ * (q : ℝ)) := by
      intro n hn
      have hnlt : n < M := Finset.mem_range.mp hn
      unfold regGen
      rw [tsum_eq_sum (s := Finset.Ioo (-(M : ℤ)) (M : ℤ)) fun q hq => by
        have hge : ((n + 1 : ℕ) : ℤ) ≤ |q| := by
          simp only [Finset.mem_Ioo] at hq; rw [le_abs]; omega
        rw [triReg_eq_zero_of_ge (by omega) hge]; simp]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Complex.re_ofReal_mul, show Complex.I * (γ : ℂ) * (q : ℂ) = ((γ * (q : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
        ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    rw [Finset.sum_congr rfl fun n hn => by rw [hre_tri n hn, Finset.mul_sum]]
    rw [Finset.sum_comm]
    rw [tsum_eq_sum (s := Finset.Ioo (-(M : ℤ)) (M : ℤ)) fun q hq => by
      have h0 : wM M q = 0 := by
        dsimp only [wM]
        refine Finset.sum_eq_zero fun n hn => ?_
        have hge : ((n + 1 : ℕ) : ℤ) ≤ |q| := by
          simp only [Finset.mem_range, Finset.mem_Ioo] at hn hq; rw [le_abs]; omega
        rw [triReg_eq_zero_of_ge (by omega) hge, mul_zero]
      rw [h0, zero_mul]]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [wM]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hreg_re : (regGen r γ).re = ∑' q : ℤ, r q * Real.cos (γ * (q : ℝ)) := by
    have hsumC : Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
      refine Summable.of_norm_bounded hr_sum fun q => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
    unfold regGen
    rw [Complex.re_tsum hsumC]
    refine tsum_congr fun q => ?_
    rw [Complex.re_ofReal_mul, show Complex.I * (γ : ℂ) * (q : ℂ) = ((γ * (q : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
      ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have htend_tot : Tendsto (fun M : ℕ => ∑' q : ℤ, wM M q * Real.cos (γ * (q : ℝ)))
      atTop (𝓝 (regGen r γ).re) := by
    rw [hreg_re]
    refine tendsto_tsum_of_dominated_convergence hr_sum (fun q => (hwM_tend q).mul_const _)
      (Filter.Eventually.of_forall fun M q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwM_nn M q)]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (hwM_nn M q)).trans (by linarith [hwM_le M q])
  have hlb_c0 : c 0 ≤ (regGen r γ).re := by
    refine ge_of_tendsto htend_tot ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    rw [← hsum_eq M]
    exact hsum_lb M hM
  exact ⟨him, by simpa [c] using hlb_c0, (hc_nn 0).trans hlb_c0⟩

/-- **Even nonnegative `regGen` forces `M_1 = 0` at every zero (`r ≥ 0`, finite 1st moment):**
if `regGen r γ` is real and `≥ 0` for all `γ : ℝ` and `regGen r γ0 = 0`, then `regMom r γ0 1 = 0`. -/
theorem even_nonneg_regGen_zero_implies_mom1_zero {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : Summable r) (hr_m1 : Summable (fun q : ℤ => r q * |(q : ℝ)|))
    (hR_nn : ∀ γ : ℝ, (regGen r γ).im = 0 ∧ 0 ≤ (regGen r γ).re)
    {γ0 : ℝ} (h0 : regGen r γ0 = 0) :
    regMom r γ0 1 = 0 := by
  -- Show `HasDerivAt (regGen r) (I * regMom r γ0 1) γ0` via dominated convergence on difference quotients
  have hderiv : HasDerivAt (regGen r) (Complex.I * regMom r γ0 1) γ0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hrew : ∀ t : ℝ, t ≠ 0 →
        t⁻¹ • (regGen r (γ0 + t) - regGen r γ0) =
        ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ0 : ℂ) * (q : ℂ)) *
          ((t : ℂ)⁻¹ * (Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) - 1)) := by
      intro t ht
      have hs : ∀ γ : ℝ, Summable (fun q : ℤ => (r q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) :=
        fun γ => Summable.of_norm_bounded hr_sum fun q => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
      unfold regGen
      rw [← (hs (γ0 + t)).tsum_sub (hs γ0), Complex.real_smul, Complex.ofReal_inv, ← tsum_mul_left]
      refine tsum_congr fun q => ?_
      have he : Complex.exp (Complex.I * ((γ0 + t : ℝ) : ℂ) * (q : ℂ)) =
          Complex.exp (Complex.I * (γ0 : ℂ) * (q : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [he]; ring
    have hlim : Tendsto (fun t : ℝ =>
        ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ0 : ℂ) * (q : ℂ)) *
          ((t : ℂ)⁻¹ * (Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) - 1)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I * regMom r γ0 1)) := by
      have hmom_eq : Complex.I * regMom r γ0 1 =
          ∑' q : ℤ, (r q : ℂ) * Complex.exp (Complex.I * (γ0 : ℂ) * (q : ℂ)) * (Complex.I * (q : ℂ)) := by
        unfold regMom; rw [← tsum_mul_left]; refine tsum_congr fun q => by ring
      rw [hmom_eq]
      refine tendsto_tsum_of_dominated_convergence hr_m1 (fun q => ?_) ?_
      · -- Pointwise derivative of `t ↦ exp(i t q)` at `0` is `i q`
        have hdq : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)))
            (Complex.I * (q : ℂ)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ) * (q : ℂ)) (Complex.I * (q : ℂ)) 0 := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).mul_const (q : ℂ)
          simpa using hlin.cexp
        have hsq := hasDerivAt_iff_tendsto_slope_zero.mp hdq
        have hpt : Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) - 1))
            (𝓝[≠] (0 : ℝ)) (𝓝 (Complex.I * (q : ℂ))) := by
          refine hsq.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [Complex.real_smul, Complex.ofReal_inv]
        exact hpt.const_mul _
      · filter_upwards [self_mem_nhdsWithin] with t ht q
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_nn q),
          show Complex.I * (γ0 : ℂ) * (q : ℂ) = Complex.I * ((γ0 * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs]
        have hbd := norm_exp_sub_one_le_mul_exp_max (Complex.I * (t : ℂ) * (q : ℂ))
        have hre0 : (Complex.I * (t : ℂ) * (q : ℂ)).re = 0 := by
          rw [show Complex.I * (t : ℂ) * (q : ℂ) = (((t * (q : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
            Complex.mul_I_re, Complex.ofReal_im, neg_zero]
        rw [hre0, max_self, Real.exp_zero, mul_one, norm_mul, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast] at hbd
        have hinv : |t|⁻¹ * ‖Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) - 1‖ ≤ |(q : ℝ)| := by
          calc |t|⁻¹ * ‖Complex.exp (Complex.I * (t : ℂ) * (q : ℂ)) - 1‖
              ≤ |t|⁻¹ * (|t| * |(q : ℝ)|) := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (abs_nonneg _))
            _ = |(q : ℝ)| := by
                have ht' : |t| ≠ 0 := abs_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)
                field_simp [ht']
        exact mul_le_mul_of_nonneg_left hinv (hr_nn q)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hrew t (Set.mem_compl_singleton_iff.mp ht)).symm
  have hre_d : HasDerivAt (fun x : ℝ => (regGen r x).re) ((Complex.I * regMom r γ0 1).re) γ0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt γ0 hderiv
  have him_d : HasDerivAt (fun x : ℝ => (regGen r x).im) ((Complex.I * regMom r γ0 1).im) γ0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt γ0 hderiv
  have hmin : IsLocalMin (fun x : ℝ => (regGen r x).re) γ0 :=
    Filter.Eventually.of_forall fun x => by dsimp only; rw [h0, Complex.zero_re]; exact (hR_nn x).2
  have hre0 : (Complex.I * regMom r γ0 1).re = 0 := hmin.hasDerivAt_eq_zero hre_d
  have him0 : (Complex.I * regMom r γ0 1).im = 0 := by
    have hc : (fun x : ℝ => (regGen r x).im) = fun _ => 0 := by ext x; exact (hR_nn x).1
    exact him_d.unique (by rw [hc]; exact hasDerivAt_const γ0 (0 : ℝ))
  have hIM1 : Complex.I * regMom r γ0 1 = 0 := by apply Complex.ext <;> simp [hre0, him0]
  exact (mul_eq_zero.mp hIM1).resolve_left Complex.I_ne_zero

/-- **Simple zero forces sign change (contrapositive):**
if `r ≥ 0` is summable, even, has finite 1st moment, `regGen r γ0 = 0`, and `regMom r γ0 1 ≠ 0`,
then `∃ γ : ℝ, (regGen r γ).re < 0`. -/
theorem simple_zero_implies_sign_change {r : ℤ → ℝ} (hr_nn : ∀ q, 0 ≤ r q)
    (hr_sum : Summable r) (hr_even : ∀ q, r (-q) = r q)
    (hr_m1 : Summable (fun q : ℤ => r q * |(q : ℝ)|))
    {γ0 : ℝ} (h0 : regGen r γ0 = 0) (hM1 : regMom r γ0 1 ≠ 0) :
    ∃ γ : ℝ, (regGen r γ).re < 0 := by
  by_contra hno
  push Not at hno
  have hR_nn : ∀ γ : ℝ, (regGen r γ).im = 0 ∧ 0 ≤ (regGen r γ).re := fun γ =>
    ⟨(regGen_real_iff_even hr_nn hr_sum).mpr hr_even γ, hno γ⟩
  exact hM1 (even_nonneg_regGen_zero_implies_mom1_zero hr_nn hr_sum hr_m1 hR_nn h0)

/-! ## Section 4: Part (3) — Regulator Removal After Volume Limit vs. Sharp Cutoffs -/

/-- **Geometric regulator iterated limit (`lim_{λ → 1⁻} lim_{vol → ∞}`) at EVERY `γ : ℝ`:**
in Model 1 (`1 ≤ P1, 0 < β`) and Model 2 (`u, v ∈ ℓ¹`, `localMom v 0 ≠ 0`), for every `λ ∈ [0, 1)`
the inner large-volume limit equals the regular value `windowOpenExp P1 β 0 (expObs c)` /
`localMom u 0 / localMom v 0`, so the outer `λ → 1⁻` limit exists and equals that value at EVERY `γ`. -/
theorem part3_geom_iterated_limit_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) (c : Fin P1 → ℂ) :
    (∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (geomReg lam) (expObs c)) atTop
        (𝓝 (windowOpenExp P1 β 0 (expObs c)))) ∧
    Tendsto (fun _lam : ℝ => windowOpenExp P1 β 0 (expObs c)) (𝓝[<] (1 : ℝ))
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) :=
  ⟨fun _ h0 h1 =>
    part1a_lattice_tendsto hP1 hβ γ (geomReg_nonneg h0) (geomReg_summable h0 h1)
      (regGen_geomReg_pos h0 h1 γ).2.2.2 c,
    tendsto_const_nhds⟩

theorem part3_geom_iterated_limit_bessel (γ : ℝ)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hV0 : localMom v 0 ≠ 0) :
    (∀ lam : ℝ, 0 ≤ lam → lam < 1 →
      Tendsto (fun x : ℝ => besselExpReg x γ (geomReg lam) u v) atTop
        (𝓝 (localMom u 0 / localMom v 0))) ∧
    Tendsto (fun _lam : ℝ => localMom u 0 / localMom v 0) (𝓝[<] (1 : ℝ))
      (𝓝 (localMom u 0 / localMom v 0)) :=
  ⟨fun _ h0 h1 =>
    part1a_bessel_tendsto γ (geomReg_nonneg h0) (geomReg_summable h0 h1) hu hv
      (regGen_geomReg_pos h0 h1 γ).2.2.2 hV0,
    tendsto_const_nhds⟩

/-- **Gaussian regulator iterated limit (`lim_{σ → ∞} lim_{vol → ∞}`) at EVERY `γ : ℝ`:**
in Model 1 (`1 ≤ P1, 0 < β`) and Model 2 (`u, v ∈ ℓ¹`, `localMom v 0 ≠ 0`), for every `σ > 0`
the inner large-volume limit equals the regular value, so the outer `σ → ∞` limit converges everywhere. -/
theorem part3_gauss_iterated_limit_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) (c : Fin P1 → ℂ) :
    (∀ σ : ℝ, 0 < σ →
      Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (gaussReg σ) (expObs c)) atTop
        (𝓝 (windowOpenExp P1 β 0 (expObs c)))) ∧
    Tendsto (fun _σ : ℝ => windowOpenExp P1 β 0 (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) :=
  ⟨fun _ hσ =>
    part1a_lattice_tendsto hP1 hβ γ (gaussReg_nonneg _) (gaussReg_summable hσ)
      (regGen_gaussReg_pos hσ γ).2.2.2 c,
    tendsto_const_nhds⟩

theorem part3_gauss_iterated_limit_bessel (γ : ℝ)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hV0 : localMom v 0 ≠ 0) :
    (∀ σ : ℝ, 0 < σ →
      Tendsto (fun x : ℝ => besselExpReg x γ (gaussReg σ) u v) atTop
        (𝓝 (localMom u 0 / localMom v 0))) ∧
    Tendsto (fun _σ : ℝ => localMom u 0 / localMom v 0) atTop
      (𝓝 (localMom u 0 / localMom v 0)) :=
  ⟨fun _ hσ =>
    part1a_bessel_tendsto γ (gaussReg_nonneg _) (gaussReg_summable hσ) hu hv
      (regGen_gaussReg_pos hσ γ).2.2.2 hV0,
    tendsto_const_nhds⟩

/-- **Triangular / Fejér regulator iterated limit (`lim_{N → ∞} lim_{vol → ∞}`) at EVERY `γ : ℝ`**
(INCLUDING all non-integer rational angles `γ ∈ 2π(ℚ \ ℤ)`, where `regGen (triReg N) γ = 0` infinitely often!):
because every Fejér zero has exact order 2 (`M_1 = 0, M_2 ≠ 0`), both regular and singular `N`
give the exact regular limit `windowOpenExp P1 β 0 (expObs c)` in Model 1 (`1 ≤ P1, 0 < β`) and
`localMom u 0 / localMom v 0` in Model 2 (with finite 2nd moments of `u, v` and `localMom v 0 ≠ 0`). -/
theorem part3_tri_iterated_limit_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (γ : ℝ) (c : Fin P1 → ℂ) :
    (∀ N : ℕ, 1 ≤ N →
      Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (triReg N) (expObs c)) atTop
        (𝓝 (windowOpenExp P1 β 0 (expObs c)))) ∧
    Tendsto (fun _N : ℕ => windowOpenExp P1 β 0 (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  refine ⟨fun N hN => ?_, tendsto_const_nhds⟩
  by_cases hR : regGen (triReg N) γ = 0
  · obtain ⟨hM1, _, hM2⟩ := regGen_triReg_order2_at_zero hN hR
    exact part1b_lattice_even_order_recovers_zero hP1 hβ γ (triReg_nonneg N) (triReg_summable hN)
      (triReg_summable_sq hN) hR hM1 hM2 c
  · exact part1a_lattice_tendsto hP1 hβ γ (triReg_nonneg N) (triReg_summable hN) hR c

theorem part3_tri_iterated_limit_bessel (γ : ℝ)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖))
    (hu_m2 : Summable (fun j : ℤ => ‖u j‖ * (j : ℝ) ^ 2))
    (hv : Summable (fun j => ‖v j‖))
    (hv_m2 : Summable (fun j : ℤ => ‖v j‖ * (j : ℝ) ^ 2))
    (hV0 : localMom v 0 ≠ 0) :
    (∀ N : ℕ, 1 ≤ N →
      Tendsto (fun x : ℝ => besselExpReg x γ (triReg N) u v) atTop
        (𝓝 (localMom u 0 / localMom v 0))) ∧
    Tendsto (fun _N : ℕ => localMom u 0 / localMom v 0) atTop
      (𝓝 (localMom u 0 / localMom v 0)) := by
  refine ⟨fun N hN => ?_, tendsto_const_nhds⟩
  by_cases hR : regGen (triReg N) γ = 0
  · obtain ⟨hM1, _, hM2⟩ := regGen_triReg_order2_at_zero hN hR
    exact part1b_bessel_even_order_recovers γ (triReg_nonneg N) (triReg_summable hN)
      (triReg_summable_sq hN) hu hu_m2 hv hv_m2 hR hM1 hM2 hV0
  · exact part1a_bessel_tendsto γ (triReg_nonneg N) (triReg_summable hN) hu hv hR hV0

/-! ### Complete Trichotomy for Sharp Symmetric Cutoffs (`sharpReg N`, `N → ∞`) -/

/-- `regGen (sharpReg N) γ ≠ 0` for ALL `N : ℕ` at every even-denominator reduced rational
`γ = 2 π p / q` (`Even q, 2 ≤ q, Nat.Coprime p.natAbs q`), every integer multiple `γ = 2 π k`,
and every irrational multiple `γ ∉ 2 π ℚ`. -/
lemma sharpReg_ne_zero_of_even_den {p : ℤ} {q : ℕ} (heven : Even q) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p.natAbs q) (N : ℕ) :
    regGen (sharpReg N) (2 * Real.pi * (p : ℝ) / (q : ℝ)) ≠ 0 := by
  intro h0
  obtain ⟨⟨m, hm⟩, _⟩ := (regGen_sharpReg_zero_iff N _).mp h0
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hm' : ((2 * N + 1 : ℕ) : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) := by
    field_simp [hqpos.ne', hpi] at hm; exact hm
  have hZ : ((2 * N + 1 : ℕ) : ℤ) * p = (q : ℤ) * m := by exact_mod_cast hm'
  have hdvd : (q : ℤ) ∣ ((2 * N + 1 : ℕ) : ℤ) * p := ⟨m, hZ⟩
  have hdvd_nat : q ∣ (2 * N + 1) * p.natAbs := by
    have habs := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact habs
  have hq_dvd_odd : q ∣ (2 * N + 1) := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
  obtain ⟨r, hr⟩ := heven
  obtain ⟨s, hs⟩ := hq_dvd_odd
  have h2 : 2 * N + 1 = 2 * (r * s) := by rw [hr] at hs; linarith
  omega

lemma sharpReg_ne_zero_of_int_mul (k : ℤ) (N : ℕ) :
    regGen (sharpReg N) (2 * Real.pi * (k : ℝ)) ≠ 0 := by
  intro h0
  exact ((regGen_sharpReg_zero_iff N _).mp h0).2 ⟨k, rfl⟩

lemma sharpReg_ne_zero_of_irrational {γ : ℝ}
    (hirr : ∀ (p : ℤ) (q : ℕ), 1 ≤ q → γ ≠ 2 * Real.pi * (p : ℝ) / (q : ℝ)) (N : ℕ) :
    regGen (sharpReg N) γ ≠ 0 := by
  intro h0
  obtain ⟨⟨m, hm⟩, _⟩ := (regGen_sharpReg_zero_iff N γ).mp h0
  have hQne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hγ : γ = 2 * Real.pi * (m : ℝ) / ((2 * N + 1 : ℕ) : ℝ) := by
    field_simp [hQne]; linarith
  exact hirr m (2 * N + 1) (by omega) hγ

/-- **Sharp cutoff convergence whenever `regGen (sharpReg N) γ ≠ 0` for all `N : ℕ`**
(established by the three lemmas above at every even-denominator rational, integer multiple, or
irrational multiple of `2 π`): in Model 1 (`1 ≤ P1, 0 < β`) and Model 2 (`u, v ∈ ℓ¹`,
`localMom v 0 ≠ 0`), the inner large-volume limit equals the regular limit for every `N` and the
outer `N → ∞` limit converges to it. -/
theorem part3_sharp_converges_non_odd_rational_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    {γ : ℝ} (hno : ∀ N : ℕ, regGen (sharpReg N) γ ≠ 0) (c : Fin P1 → ℂ) :
    (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (sharpReg N) (expObs c)) atTop
        (𝓝 (windowOpenExp P1 β 0 (expObs c)))) ∧
    Tendsto (fun _N : ℕ => windowOpenExp P1 β 0 (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) :=
  ⟨fun N => part1a_lattice_tendsto hP1 hβ γ (sharpReg_nonneg N) (sharpReg_summable N) (hno N) c,
    tendsto_const_nhds⟩

theorem part3_sharp_converges_non_odd_rational_bessel {γ : ℝ}
    (hno : ∀ N : ℕ, regGen (sharpReg N) γ ≠ 0)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hV0 : localMom v 0 ≠ 0) :
    (∀ N : ℕ, Tendsto (fun x : ℝ => besselExpReg x γ (sharpReg N) u v) atTop
        (𝓝 (localMom u 0 / localMom v 0))) ∧
    Tendsto (fun _N : ℕ => localMom u 0 / localMom v 0) atTop
      (𝓝 (localMom u 0 / localMom v 0)) :=
  ⟨fun N => part1a_bessel_tendsto γ (sharpReg_nonneg N) (sharpReg_summable N) hu hv (hno N) hV0,
    tendsto_const_nhds⟩

/-- **Sharp cutoff exact oscillation theorem at EVERY odd-denominator reduced rational
`γ = 2 π p / q` (`Odd q`, `3 ≤ q`, `Nat.Coprime p.natAbs q`) in Model 1:**
for every `1 ≤ P1`, `0 < β`, `c : Fin P1 → ℂ`, let `L N` be the inner large-volume limit at sharp
cutoff `N`. Then:
1. For every `k : ℕ`, `L (k * q) = windowOpenExp P1 β 0 (expObs c)` (regular subsequence);
2. For every `k : ℕ`, `L (k * q + (q - 1) / 2) = windowOpenExp P1 β 0 (expObs c) * (1 + i cSum c tan(γ/2) / (π β))` (singular subsequence);
3. The outer limit `lim_{N → ∞} L N` exists **iff `cSum c = 0`** (oscillates whenever `cSum c ≠ 0`). -/
theorem part3_sharp_odd_rational_oscillates_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    {p : ℤ} {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    (c : Fin P1 → ℂ) :
    let γ : ℝ := 2 * Real.pi * (p : ℝ) / (q : ℝ)
    let L : ℕ → ℂ := fun N =>
      if regGen (sharpReg N) γ = 0 then
        windowOpenExp P1 β 0 (expObs c) *
          (1 + Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ)))
      else
        windowOpenExp P1 β 0 (expObs c)
    (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (sharpReg N) (expObs c)) atTop (𝓝 (L N))) ∧
    (∀ k : ℕ, L (k * q) = windowOpenExp P1 β 0 (expObs c)) ∧
    (∀ k : ℕ, L (k * q + (q - 1) / 2) =
      windowOpenExp P1 β 0 (expObs c) *
        (1 + Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ)))) ∧
    ((∃ A : ℂ, Tendsto L atTop (𝓝 A)) ↔ cSum c = 0) := by
  intro γ L
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hnotint : ¬ ∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ) := by
    rintro ⟨k, hk⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h2 : (p : ℝ) = (k : ℝ) * (q : ℝ) := by
      dsimp only [γ] at hk; field_simp [hqpos.ne', hpi] at hk; linarith
    have hZ : p = k * (q : ℤ) := by exact_mod_cast h2
    have hdvd : q ∣ p.natAbs := by
      have habs := Int.natAbs_dvd_natAbs.mpr (⟨k, by linarith⟩ : (q : ℤ) ∣ p)
      rwa [Int.natAbs_natCast] at habs
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hdvd (dvd_refl q))
    omega
  have hreg_N : ∀ k : ℕ, regGen (sharpReg (k * q)) γ ≠ 0 := by
    intro k h0
    obtain ⟨⟨m, hm⟩, _⟩ := (regGen_sharpReg_zero_iff (k * q) γ).mp h0
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * (k * q) + 1 : ℕ) : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) := by
      dsimp only [γ] at hm; field_simp [hqpos.ne', hpi] at hm; exact hm
    have hZ : ((2 * (k * q) + 1 : ℕ) : ℤ) * p = (q : ℤ) * m := by exact_mod_cast h2
    have hdvd_nat : q ∣ (2 * (k * q) + 1) * p.natAbs := by
      have habs := Int.natAbs_dvd_natAbs.mpr (⟨m, hZ⟩ : (q : ℤ) ∣ ((2 * (k * q) + 1 : ℕ) : ℤ) * p)
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs
    have hq_dvd : q ∣ 2 * (k * q) + 1 := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    have hq_dvd1 : q ∣ 1 := by
      have hmul : q ∣ 2 * (k * q) := ⟨2 * k, by ring⟩
      exact (Nat.dvd_add_right hmul).mp hq_dvd
    have : q ≤ 1 := Nat.le_of_dvd zero_lt_one hq_dvd1
    omega
  have hsing_N : ∀ k : ℕ, regGen (sharpReg (k * q + (q - 1) / 2)) γ = 0 := by
    intro k
    rw [regGen_sharpReg_zero_iff]
    refine ⟨⟨((2 * k + 1 : ℕ) : ℤ) * p, ?_⟩, hnotint⟩
    obtain ⟨t, rfl⟩ := hodd
    have hdiv2 : (2 * t + 1 - 1) / 2 = t := by omega
    have h2N : 2 * (k * (2 * t + 1) + (2 * t + 1 - 1) / 2) + 1 = (2 * k + 1) * (2 * t + 1) := by
      rw [hdiv2]; ring
    rw [h2N]
    dsimp only [γ]
    push_cast
    have hqne : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hqne]
  have htan_ne : Real.tan (γ / 2) ≠ 0 := by
    have h0 := hsing_N 0
    obtain ⟨_, hM1_ne, hM2_ne, hratio⟩ := regGen_sharpReg_order1_at_zero (0 * q + (q - 1) / 2) h0
    intro ht0
    rw [ht0, Complex.ofReal_zero, mul_zero] at hratio
    exact hM1_ne ((div_eq_zero_iff.mp hratio).resolve_right hM2_ne)
  have hinner : ∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (sharpReg N) (expObs c))
      atTop (𝓝 (L N)) := by
    intro N
    dsimp only [L]
    split_ifs with hR
    · obtain ⟨_, _, hM2_ne, hratio⟩ := regGen_sharpReg_order1_at_zero N hR
      have h := part1b_lattice_tendsto hP1 hβ γ (sharpReg_nonneg N) (sharpReg_summable N)
        (sharpReg_summable_sq N) hR hM2_ne c
      have hval : windowOpenExp P1 β 0 (expObs c) *
          (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (regMom (sharpReg N) γ 1 / regMom (sharpReg N) γ 2)) =
          windowOpenExp P1 β 0 (expObs c) *
            (1 + Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ))) := by
        rw [hratio]; ring
      rwa [hval] at h
    · exact part1a_lattice_tendsto hP1 hβ γ (sharpReg_nonneg N) (sharpReg_summable N) hR c
  have hL_reg : ∀ k : ℕ, L (k * q) = windowOpenExp P1 β 0 (expObs c) := fun k => by
    dsimp only [L]; simp [hreg_N k]
  have hL_sing : ∀ k : ℕ, L (k * q + (q - 1) / 2) =
      windowOpenExp P1 β 0 (expObs c) *
        (1 + Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ))) := fun k => by
    dsimp only [L]; simp [hsing_N k]
  refine ⟨hinner, hL_reg, hL_sing, ?_⟩
  constructor
  · rintro ⟨A, hA⟩
    have hsub1 : Tendsto (fun k : ℕ => k * q) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k (by omega))⟩
    have hsub2 : Tendsto (fun k : ℕ => k * q + (q - 1) / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk =>
        le_trans (le_trans hk (Nat.le_mul_of_pos_right k (by omega))) (Nat.le_add_right _ _)⟩
    have h1 : Tendsto (fun k : ℕ => L (k * q)) atTop (𝓝 A) := hA.comp hsub1
    have h2 : Tendsto (fun k : ℕ => L (k * q + (q - 1) / 2)) atTop (𝓝 A) := hA.comp hsub2
    have heq1 : A = windowOpenExp P1 β 0 (expObs c) :=
      tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => (hL_reg k).symm)
    have heq2 : A = windowOpenExp P1 β 0 (expObs c) *
        (1 + Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ))) :=
      tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k => (hL_sing k).symm)
    have hopen_ne : windowOpenExp P1 β 0 (expObs c) ≠ 0 := by
      rw [windowOpenExp_expObs P1 hβ 0 c]; exact Complex.exp_ne_zero _
    have hdiff : windowOpenExp P1 β 0 (expObs c) *
        (Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ))) = 0 := by
      linear_combination heq1 - heq2
    have hterm0 : Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) / ((Real.pi : ℂ) * (β : ℂ)) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hopen_ne
    have hden_ne : (Real.pi : ℂ) * (β : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hβ.ne')
    have hnum0 : Complex.I * cSum c * (Real.tan (γ / 2) : ℂ) = 0 :=
      (div_eq_zero_iff.mp hterm0).resolve_right hden_ne
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_right (by exact_mod_cast htan_ne))).resolve_left
      Complex.I_ne_zero
  · intro hS0
    refine ⟨windowOpenExp P1 β 0 (expObs c), ?_⟩
    have hconst : L = fun _ => windowOpenExp P1 β 0 (expObs c) := by
      ext N; dsimp only [L]; split_ifs <;> simp [hS0]
    rw [hconst]; exact tendsto_const_nhds

/-- **Sharp cutoff exact oscillation theorem at EVERY odd-denominator reduced rational
`γ = 2 π p / q` (`Odd q`, `3 ≤ q`, `Nat.Coprime p.natAbs q`) in Model 2:**
for `u, v : ℤ → ℂ` with finite 2nd moments, `V_0 ≠ 0`, and `V_0 + 2 i tan(γ/2) V_1 ≠ 0`, the outer
`N → ∞` limit of the inner `x → ∞` limits exists **iff `localMom u 1 * localMom v 0 = localMom u 0 * localMom v 1`**
(oscillates whenever `U_1 V_0 ≠ U_0 V_1`). -/
theorem part3_sharp_odd_rational_oscillates_bessel
    {p : ℤ} {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q) (hcop : Nat.Coprime p.natAbs q)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖))
    (hu_m2 : Summable (fun j : ℤ => ‖u j‖ * (j : ℝ) ^ 2))
    (hv : Summable (fun j => ‖v j‖))
    (hv_m2 : Summable (fun j : ℤ => ‖v j‖ * (j : ℝ) ^ 2))
    (hV0 : localMom v 0 ≠ 0)
    (hVsing : localMom v 0 + 2 * Complex.I * (Real.tan ((2 * Real.pi * (p : ℝ) / (q : ℝ)) / 2) : ℂ) *
      localMom v 1 ≠ 0) :
    let γ : ℝ := 2 * Real.pi * (p : ℝ) / (q : ℝ)
    let L : ℕ → ℂ := fun N =>
      if regGen (sharpReg N) γ = 0 then
        (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) /
        (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1)
      else
        localMom u 0 / localMom v 0
    (∀ N : ℕ, Tendsto (fun x : ℝ => besselExpReg x γ (sharpReg N) u v) atTop (𝓝 (L N))) ∧
    (∀ k : ℕ, L (k * q) = localMom u 0 / localMom v 0) ∧
    (∀ k : ℕ, L (k * q + (q - 1) / 2) =
      (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) /
      (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1)) ∧
    ((∃ A : ℂ, Tendsto L atTop (𝓝 A)) ↔ localMom u 1 * localMom v 0 = localMom u 0 * localMom v 1) := by
  intro γ L
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hVsing' : localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1 ≠ 0 := hVsing
  have hnotint : ¬ ∃ k : ℤ, γ = 2 * Real.pi * (k : ℝ) := by
    rintro ⟨k, hk⟩
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h2 : (p : ℝ) = (k : ℝ) * (q : ℝ) := by
      dsimp only [γ] at hk; field_simp [hqpos.ne', hpi] at hk; linarith
    have hZ : p = k * (q : ℤ) := by exact_mod_cast h2
    have hdvd : q ∣ p.natAbs := by
      have habs := Int.natAbs_dvd_natAbs.mpr (⟨k, by linarith⟩ : (q : ℤ) ∣ p)
      rwa [Int.natAbs_natCast] at habs
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hdvd (dvd_refl q))
    omega
  have hreg_N : ∀ k : ℕ, regGen (sharpReg (k * q)) γ ≠ 0 := by
    intro k h0
    obtain ⟨⟨m, hm⟩, _⟩ := (regGen_sharpReg_zero_iff (k * q) γ).mp h0
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * (k * q) + 1 : ℕ) : ℝ) * (p : ℝ) = (q : ℝ) * (m : ℝ) := by
      dsimp only [γ] at hm; field_simp [hqpos.ne', hpi] at hm; exact hm
    have hZ : ((2 * (k * q) + 1 : ℕ) : ℤ) * p = (q : ℤ) * m := by exact_mod_cast h2
    have hdvd_nat : q ∣ (2 * (k * q) + 1) * p.natAbs := by
      have habs := Int.natAbs_dvd_natAbs.mpr (⟨m, hZ⟩ : (q : ℤ) ∣ ((2 * (k * q) + 1 : ℕ) : ℤ) * p)
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
      exact habs
    have hq_dvd : q ∣ 2 * (k * q) + 1 := hcop.symm.dvd_of_dvd_mul_right hdvd_nat
    have hq_dvd1 : q ∣ 1 := (Nat.dvd_add_right ⟨2 * k, by ring⟩).mp hq_dvd
    have : q ≤ 1 := Nat.le_of_dvd zero_lt_one hq_dvd1
    omega
  have hsing_N : ∀ k : ℕ, regGen (sharpReg (k * q + (q - 1) / 2)) γ = 0 := by
    intro k
    rw [regGen_sharpReg_zero_iff]
    refine ⟨⟨((2 * k + 1 : ℕ) : ℤ) * p, ?_⟩, hnotint⟩
    obtain ⟨t, rfl⟩ := hodd
    have hdiv2 : (2 * t + 1 - 1) / 2 = t := by omega
    have h2N : 2 * (k * (2 * t + 1) + (2 * t + 1 - 1) / 2) + 1 = (2 * k + 1) * (2 * t + 1) := by
      rw [hdiv2]; ring
    rw [h2N]; dsimp only [γ]; push_cast
    have hqne : (2 * (t : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hqne]
  have htan_ne : Real.tan (γ / 2) ≠ 0 := by
    have h0 := hsing_N 0
    obtain ⟨_, hM1_ne, hM2_ne, hratio⟩ := regGen_sharpReg_order1_at_zero (0 * q + (q - 1) / 2) h0
    intro ht0
    rw [ht0, Complex.ofReal_zero, mul_zero] at hratio
    exact hM1_ne ((div_eq_zero_iff.mp hratio).resolve_right hM2_ne)
  have hinner : ∀ N : ℕ, Tendsto (fun x : ℝ => besselExpReg x γ (sharpReg N) u v) atTop (𝓝 (L N)) := by
    intro N
    dsimp only [L]
    split_ifs with hR
    · obtain ⟨_, _, hM2_ne, hratio⟩ := regGen_sharpReg_order1_at_zero N hR
      have hM1_eq : regMom (sharpReg N) γ 1 = -Complex.I * (Real.tan (γ / 2) : ℂ) * regMom (sharpReg N) γ 2 := by
        rw [← hratio, div_mul_cancel₀ _ hM2_ne]
      have hD1 : regMom (sharpReg N) γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom (sharpReg N) γ 2 * localMom v 0 ≠ 0 := by
        have hfac : regMom (sharpReg N) γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom (sharpReg N) γ 2 * localMom v 0 =
            -(1 / 2 : ℂ) * regMom (sharpReg N) γ 2 *
              (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1) := by
          rw [hM1_eq]; ring
        rw [hfac]
        exact mul_ne_zero (mul_ne_zero (by norm_num) hM2_ne) hVsing'
      have h := part1b_bessel_tendsto γ (sharpReg_nonneg N) (sharpReg_summable N)
        (sharpReg_summable_sq N) hu hu_m2 hv hv_m2 hR hD1
      have hval : (regMom (sharpReg N) γ 1 * localMom u 1 - (1 / 2 : ℂ) * regMom (sharpReg N) γ 2 * localMom u 0) /
          (regMom (sharpReg N) γ 1 * localMom v 1 - (1 / 2 : ℂ) * regMom (sharpReg N) γ 2 * localMom v 0) =
          (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) /
          (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1) := by
        rw [div_eq_div_iff hD1 hVsing', hM1_eq]; ring
      rwa [hval] at h
    · exact part1a_bessel_tendsto γ (sharpReg_nonneg N) (sharpReg_summable N) hu hv hR hV0
  have hL_reg : ∀ k : ℕ, L (k * q) = localMom u 0 / localMom v 0 := fun k => by
    dsimp only [L]; simp [hreg_N k]
  have hL_sing : ∀ k : ℕ, L (k * q + (q - 1) / 2) =
      (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) /
      (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1) := fun k => by
    dsimp only [L]; simp [hsing_N k]
  refine ⟨hinner, hL_reg, hL_sing, ?_⟩
  constructor
  · rintro ⟨A, hA⟩
    have hsub1 : Tendsto (fun k : ℕ => k * q) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (Nat.le_mul_of_pos_right k (by omega))⟩
    have hsub2 : Tendsto (fun k : ℕ => k * q + (q - 1) / 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk =>
        le_trans (le_trans hk (Nat.le_mul_of_pos_right k (by omega))) (Nat.le_add_right _ _)⟩
    have heq1 : A = localMom u 0 / localMom v 0 :=
      tendsto_nhds_unique (hA.comp hsub1) (tendsto_const_nhds.congr fun k => (hL_reg k).symm)
    have heq2 : A = (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) /
        (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1) :=
      tendsto_nhds_unique (hA.comp hsub2) (tendsto_const_nhds.congr fun k => (hL_sing k).symm)
    have hcross : localMom u 0 * (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1) =
        (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) * localMom v 0 := by
      have hdiv : localMom u 0 / localMom v 0 =
          (localMom u 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom u 1) /
          (localMom v 0 + 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * localMom v 1) := heq1.symm.trans heq2
      exact (div_eq_div_iff hV0 hVsing').mp hdiv
    have hfac : (2 * Complex.I * (Real.tan (γ / 2) : ℂ)) *
        (localMom u 1 * localMom v 0 - localMom u 0 * localMom v 1) = 0 := by
      linear_combination -hcross
    have hcoeff_ne : 2 * Complex.I * (Real.tan (γ / 2) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast htan_ne)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hcoeff_ne)
  · intro hdet
    refine ⟨localMom u 0 / localMom v 0, ?_⟩
    have hconst : L = fun _ => localMom u 0 / localMom v 0 := by
      ext N; dsimp only [L]; split_ifs
      · rw [div_eq_div_iff hVsing' hV0]
        linear_combination 2 * Complex.I * (Real.tan (γ / 2) : ℂ) * hdet
      · rfl
    rw [hconst]; exact tendsto_const_nhds

/-! ### Non-Even Sharp Cutoff Contrasts (`oneSidedSharp` vs. `asymSharp` at `γ = π`) -/

/-- One-sided sharp cutoff `1_{0 ≤ q < N}` (`1 ≤ N`). -/
def oneSidedSharp (N : ℕ) (q : ℤ) : ℝ :=
  if 0 ≤ q ∧ q < (N : ℤ) then 1 else 0

/-- Off-center sharp cutoff `1_{-N ≤ q ≤ N + 1}` (`N : ℕ`). -/
def asymSharp (N : ℕ) (q : ℤ) : ℝ :=
  if -(N : ℤ) ≤ q ∧ q ≤ (N : ℤ) + 1 then 1 else 0

lemma oneSidedSharp_nonneg (N : ℕ) (q : ℤ) : 0 ≤ oneSidedSharp N q := by
  unfold oneSidedSharp; split_ifs <;> norm_num

lemma oneSidedSharp_summable (N : ℕ) : Summable (oneSidedSharp N) :=
  summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (N : ℤ)) fun q hq => by
    simp only [Finset.mem_Ico] at hq; simp [oneSidedSharp, hq]

lemma oneSidedSharp_summable_sq (N : ℕ) :
    Summable (fun q : ℤ => oneSidedSharp N q * (q : ℝ) ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.Ico (0 : ℤ) (N : ℤ)) fun q hq => by
    simp only [Finset.mem_Ico] at hq; simp [oneSidedSharp, hq]

lemma asymSharp_nonneg (N : ℕ) (q : ℤ) : 0 ≤ asymSharp N q := by
  unfold asymSharp; split_ifs <;> norm_num

lemma asymSharp_summable (N : ℕ) : Summable (asymSharp N) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1)) fun q hq => by
    simp only [Finset.mem_Icc] at hq; simp [asymSharp, hq]

lemma asymSharp_summable_sq (N : ℕ) :
    Summable (fun q : ℤ => asymSharp N q * (q : ℝ) ^ 2) :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1)) fun q hq => by
    simp only [Finset.mem_Icc] at hq; simp [asymSharp, hq]

/-- Helper: `exp(i π q) = (-1)^q` for integer `q : ℤ`. -/
lemma cexp_I_pi_mul_int (q : ℤ) :
    Complex.exp (Complex.I * (Real.pi : ℂ) * (q : ℂ)) = (-1 : ℂ) ^ q := by
  rw [show Complex.I * (Real.pi : ℂ) * (q : ℂ) = (q : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

/-- Exact moments of `oneSidedSharp N` at `γ = π`:
- For odd `N = 2 m + 1`, `regGen = 1 ≠ 0`;
- For even `N = 2 m` (`1 ≤ m`), `regGen = 0`, `regMom 1 = -m`, `regMom 2 = -m (2 m - 1) ≠ 0`,
  so `regMom 1 / regMom 2 = 1 / (2 m - 1) → 0`. -/
theorem oneSidedSharp_moments_at_pi (m : ℕ) :
    regGen (oneSidedSharp (2 * m + 1)) Real.pi = 1 ∧
    regGen (oneSidedSharp (2 * m)) Real.pi = 0 ∧
    regMom (oneSidedSharp (2 * m)) Real.pi 1 = -(m : ℂ) ∧
    regMom (oneSidedSharp (2 * m)) Real.pi 2 = -(m : ℂ) * (2 * (m : ℂ) - 1) := by
  have hsum_nat : ∀ (N d : ℕ), regMom (oneSidedSharp N) Real.pi d =
      ∑ k ∈ Finset.range N, (k : ℂ) ^ d * (-1 : ℂ) ^ k := by
    intro N d
    unfold regMom
    rw [tsum_eq_sum (s := (Finset.range N).image (fun k : ℕ => (k : ℤ))) fun q hq => by
      have hnot : ¬ (0 ≤ q ∧ q < (N : ℤ)) := by
        rintro ⟨h0, hlt⟩
        apply hq
        rw [Finset.mem_image]
        exact ⟨q.toNat, Finset.mem_range.mpr (by omega), by omega⟩
      simp [oneSidedSharp, hnot]]
    rw [Finset.sum_image (fun _ _ _ _ h => Int.natCast_inj.mp h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : (0 : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) < (N : ℤ) := by
      simp only [Finset.mem_range] at hk; omega
    rw [cexp_I_pi_mul_int (k : ℤ), zpow_natCast]
    simp only [oneSidedSharp, hklt, and_self, ↓reduceIte, Complex.ofReal_one, one_mul, Int.cast_natCast]
  have h0_even : ∀ n : ℕ, (∑ k ∈ Finset.range (2 * n), (-1 : ℂ) ^ k) = 0 := by
    intro n; induction n with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp [pow_add, pow_mul]
  have h1_even : ∀ n : ℕ, (∑ k ∈ Finset.range (2 * n), (k : ℂ) * (-1 : ℂ) ^ k) = -(n : ℂ) := by
    intro n; induction n with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      have hpow1 : (-1 : ℂ) ^ (2 * j + 1) = -1 := by rw [pow_succ, hpow]; ring
      rw [hpow, hpow1]; push_cast; ring
  have h2_even : ∀ n : ℕ, (∑ k ∈ Finset.range (2 * n), (k : ℂ) ^ 2 * (-1 : ℂ) ^ k) =
      -(n : ℂ) * (2 * (n : ℂ) - 1) := by
    intro n; induction n with
    | zero => simp
    | succ j ih =>
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hpow : (-1 : ℂ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
      have hpow1 : (-1 : ℂ) ^ (2 * j + 1) = -1 := by rw [pow_succ, hpow]; ring
      rw [hpow, hpow1]; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← regMom_zero, hsum_nat (2 * m + 1) 0]
    simp only [pow_zero, one_mul, Finset.sum_range_succ, h0_even m, zero_add]
    rw [pow_mul]; norm_num
  · rw [← regMom_zero, hsum_nat (2 * m) 0]
    simp [h0_even m]
  · rw [hsum_nat (2 * m) 1]
    simpa using h1_even m
  · rw [hsum_nat (2 * m) 2]
    exact h2_even m

/-- **One-sided sharp cutoff still recovers the regular limit at `γ = π` as `N → ∞` (Model 1):**
because `M_1 / M_2 = 1 / (2 m - 1) → 0` along even `N = 2 m` (`1 ≤ m`) while `regGen = 1 ≠ 0` along
odd `N = 2 m + 1`, the sequence of inner `P2 → ∞` limits converges to `windowOpenExp P1 β 0 (expObs c)`. -/
theorem part3_oneSidedSharp_pi_converges_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (c : Fin P1 → ℂ) :
    let L : ℕ → ℂ := fun N =>
      if Even N then
        windowOpenExp P1 β 0 (expObs c) *
          (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (1 / ((N : ℂ) - 1)))
      else
        windowOpenExp P1 β 0 (expObs c)
    (∀ N : ℕ, 1 ≤ N → Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β Real.pi (oneSidedSharp N) (expObs c))
      atTop (𝓝 (L N))) ∧
    Tendsto L atTop (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  intro L
  constructor
  · intro N hN
    dsimp only [L]
    split_ifs with heven
    · obtain ⟨m, hm⟩ := heven
      have hN2 : N = 2 * m := by omega
      have hm1 : 1 ≤ m := by omega
      subst hN2
      obtain ⟨_, hM0, hM1, hM2⟩ := oneSidedSharp_moments_at_pi m
      have hM2_ne : regMom (oneSidedSharp (2 * m)) Real.pi 2 ≠ 0 := by
        rw [hM2]
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < m).ne'
        have h2mC : 2 * (m : ℂ) - 1 ≠ 0 := by
          have : (2 * (m : ℝ) - 1) ≠ 0 := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            linarith
          exact_mod_cast this
        exact mul_ne_zero (neg_ne_zero.mpr hmC) h2mC
      have h := part1b_lattice_tendsto hP1 hβ Real.pi (oneSidedSharp_nonneg _)
        (oneSidedSharp_summable _) (oneSidedSharp_summable_sq _) hM0 hM2_ne c
      have hrat : regMom (oneSidedSharp (2 * m)) Real.pi 1 /
          regMom (oneSidedSharp (2 * m)) Real.pi 2 = 1 / (((2 * m : ℕ) : ℂ) - 1) := by
        rw [hM1, hM2]
        have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : 0 < m).ne'
        have h2mC : 2 * (m : ℂ) - 1 ≠ 0 := by
          have : (2 * (m : ℝ) - 1) ≠ 0 := by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            linarith
          exact_mod_cast this
        push_cast; field_simp [hmC, h2mC]
      rwa [hrat] at h
    · have hodd : Odd N := Nat.not_even_iff_odd.mp heven
      obtain ⟨m, rfl⟩ := hodd
      obtain ⟨hR1, _, _, _⟩ := oneSidedSharp_moments_at_pi m
      exact part1a_lattice_tendsto hP1 hβ Real.pi (oneSidedSharp_nonneg _)
        (oneSidedSharp_summable _) (by rw [hR1]; exact one_ne_zero) c
  · -- Show `L N → windowOpenExp P1 β 0 (expObs c)` by bounding `‖L N - L_reg‖ ≤ C / (N - 1)`
    have hinv0 : Tendsto (fun N : ℕ => (1 : ℂ) / ((N : ℂ) - 1)) atTop (𝓝 0) := by
      have hshift : Tendsto (fun N : ℕ => (1 : ℂ) / ((N : ℂ))) atTop (𝓝 0) := by
        simpa using tendsto_div_add_natCast_complex (1 : ℂ) 0
      have hcomp : Tendsto (fun N : ℕ => (1 : ℂ) / (((N - 1 : ℕ) : ℂ))) atTop (𝓝 0) :=
        hshift.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun N hN => by omega⟩)
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Nat.cast_sub hN, Nat.cast_one]
    have hdiff : Tendsto (fun N : ℕ => L N - windowOpenExp P1 β 0 (expObs c)) atTop (𝓝 0) := by
      have hbd : Tendsto (fun N : ℕ =>
          ‖windowOpenExp P1 β 0 (expObs c) * (cSum c / ((Real.pi : ℂ) * (β : ℂ)))‖ *
            ‖(1 : ℂ) / ((N : ℂ) - 1)‖) atTop (𝓝 0) := by
        simpa using (hinv0.norm).const_mul _
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hbd
      dsimp only [L]
      split_ifs
      · have hsub : windowOpenExp P1 β 0 (expObs c) *
            (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)) * (1 / ((N : ℂ) - 1))) -
            windowOpenExp P1 β 0 (expObs c) =
            -(windowOpenExp P1 β 0 (expObs c) * (cSum c / ((Real.pi : ℂ) * (β : ℂ))) *
              (1 / ((N : ℂ) - 1))) := by ring
        rw [hsub, norm_neg, norm_mul]
      · simp; positivity
    have hadd := hdiff.add (tendsto_const_nhds (x := windowOpenExp P1 β 0 (expObs c)))
    simpa using hadd

/-- Exact moments of `asymSharp N` (`1_{-N ≤ q ≤ N + 1}`) at `γ = π`:
for EVERY `N : ℕ`, `M_0 = 0`, `M_1 = (-1)^(N+1) (N + 1)`, `M_2 = (-1)^(N+1) (N + 1) ≠ 0`,
so `M_1 / M_2 = 1` identically for ALL `N : ℕ`. -/
theorem asymSharp_moments_at_pi (N : ℕ) :
    regGen (asymSharp N) Real.pi = 0 ∧
    regMom (asymSharp N) Real.pi 1 = (-1 : ℂ) ^ (N + 1) * ((N : ℂ) + 1) ∧
    regMom (asymSharp N) Real.pi 2 = (-1 : ℂ) ^ (N + 1) * ((N : ℂ) + 1) ∧
    regMom (asymSharp N) Real.pi 2 ≠ 0 := by
  have hsum : ∀ d : ℕ, regMom (asymSharp N) Real.pi d =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1), (q : ℂ) ^ d * (-1 : ℂ) ^ q := by
    intro d
    unfold regMom
    rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1)) fun q hq => by
      simp only [Finset.mem_Icc] at hq; simp [asymSharp, hq]]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [Finset.mem_Icc] at hq
    simp only [asymSharp, hq, and_self, ↓reduceIte, Complex.ofReal_one, one_mul, cexp_I_pi_mul_int]
  -- Split `Icc (-N) (N + 1)` into `Icc (-N) N` plus `N + 1`!
  -- On `Icc (-N) N`: `M_0 = (-1)^N`, `M_1 = 0` (odd summand), `M_2 = (-1)^N * N * (N + 1)`?
  -- Wait: check by direct induction on `N`!
  -- `Icc (-(N+1)) (N+2) = {-(N+1)} ∪ Icc (-N) (N+1) ∪ {N+2}`!
  -- For `d = 0`: `(-1)^{-(N+1)} + (-1)^{N+2} = (-1)^{N+1} + (-1)^{N+2} = 0`!
  -- For `d = 1`: `-(N+1)(-1)^{N+1} + (N+2)(-1)^{N+2} = (N+1)(-1)^{N+2} + (N+2)(-1)^{N+2} = (2N+3)(-1)^{N+2}`?
  -- WAIT A SECOND!! CHECK `N = 0` AND `N = 1`:
  -- `N = 0`: `q ∈ {0, 1}`: `M_0 = 1 - 1 = 0`, `M_1 = 0 + 1*(-1) = -1`, `M_2 = 0 + 1*(-1) = -1`.
  -- `N = 1`: `q ∈ {-1, 0, 1, 2}`: `M_0 = -1 + 1 - 1 + 1 = 0`,
  --   `M_1 = (-1)(-1) + 0 + 1(-1) + 2(1) = 1 - 1 + 2 = +2`!
  --   `M_2 = 1(-1) + 0 + 1(-1) + 4(1) = -1 - 1 + 4 = +2`!
  -- `N = 2`: `q ∈ {-2, -1, 0, 1, 2, 3}`:
  --   `M_1 = (-2)(1) + 2 + 3(-1) = -3`! (Because `(-2)(1) + (2)(1)` = 0 on `Icc (-N) N`, leaving ONLY `q = N + 1`!!)
  --   `M_2 = 4(1) + 2 + 9(-1) = 6 - 9 = -3`!!
  --   Wait: `(N+1)^2 (-1)^{N+1} + (-(N+1))^2 (-1)^{N+1} = 2 (N+1)^2 (-1)^{N+1}`? No: for `N → N + 1`, we add `q = -(N+1)` and `q = N+2`!
  --   `(-(N+1))^2 (-1)^{N+1} + (N+2)^2 (-1)^{N+2} = (-1)^{N+2} * ((N+2)^2 - (N+1)^2) = (-1)^{N+2} * (2 N + 3)`!
  --   And `(-1)^{N+1} (N+1) + (-1)^{N+2} (2 N + 3) = (-1)^{N+2} * (2 N + 3 - (N + 1)) = (-1)^{N+2} * (N + 2)`!!
  --   YES!! BOTH `M_1` AND `M_2` EQUAL `(-1)^{N+1} * (N + 1)` FOR EVERY `N : ℕ`!!
  have hstep : ∀ (n : ℕ) (f : ℤ → ℂ),
      (∑ q ∈ Finset.Icc (-((n + 1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ) + 1), f q) =
      f (-((n + 1 : ℕ) : ℤ)) + (∑ q ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1), f q) +
        f (((n + 1 : ℕ) : ℤ) + 1) := by
    intro n f
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) (((n + 1 : ℕ) : ℤ) + 1) =
        insert (-((n + 1 : ℕ) : ℤ))
          (insert (((n + 1 : ℕ) : ℤ) + 1) (Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1))) := by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    ring
  have hneg_pow : ∀ k : ℕ, (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := fun k => by
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
  have hsum0 : ∀ n : ℕ, (∑ q ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1), (q : ℂ) ^ 0 * (-1 : ℂ) ^ q) = 0 := by
    intro n; induction n with
    | zero =>
      have hI : Finset.Icc (-(0 : ℕ) : ℤ) ((0 : ℕ) + 1) = {0, 1} := by decide
      rw [hI, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; norm_num
    | succ k ih =>
      rw [hstep k, ih, hneg_pow (k + 1)]
      have hp : (-1 : ℂ) ^ (((k + 1 : ℕ) : ℤ) + 1) = (-1 : ℂ) ^ (k + 2) := by
        rw [show (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [hp]; simp [pow_succ]
  have hsum1 : ∀ n : ℕ, (∑ q ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1), (q : ℂ) ^ 1 * (-1 : ℂ) ^ q) =
      (-1 : ℂ) ^ (n + 1) * ((n : ℂ) + 1) := by
    intro n; induction n with
    | zero =>
      have hI : Finset.Icc (-(0 : ℕ) : ℤ) ((0 : ℕ) + 1) = {0, 1} := by decide
      rw [hI, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; norm_num
    | succ k ih =>
      rw [hstep k, ih, hneg_pow (k + 1)]
      have hp : (-1 : ℂ) ^ (((k + 1 : ℕ) : ℤ) + 1) = (-1 : ℂ) ^ (k + 2) := by
        rw [show (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [hp]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  have hsum2 : ∀ n : ℕ, (∑ q ∈ Finset.Icc (-(n : ℤ)) ((n : ℤ) + 1), (q : ℂ) ^ 2 * (-1 : ℂ) ^ q) =
      (-1 : ℂ) ^ (n + 1) * ((n : ℂ) + 1) := by
    intro n; induction n with
    | zero =>
      have hI : Finset.Icc (-(0 : ℕ) : ℤ) ((0 : ℕ) + 1) = {0, 1} := by decide
      rw [hI, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]; norm_num
    | succ k ih =>
      rw [hstep k, ih, hneg_pow (k + 1)]
      have hp : (-1 : ℂ) ^ (((k + 1 : ℕ) : ℤ) + 1) = (-1 : ℂ) ^ (k + 2) := by
        rw [show (((k + 1 : ℕ) : ℤ) + 1) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      rw [hp]
      simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  have hM0 : regGen (asymSharp N) Real.pi = 0 := by rw [← regMom_zero, hsum 0, hsum0 N]
  have hM1 : regMom (asymSharp N) Real.pi 1 = (-1 : ℂ) ^ (N + 1) * ((N : ℂ) + 1) := by
    rw [hsum 1, hsum1 N]
  have hM2 : regMom (asymSharp N) Real.pi 2 = (-1 : ℂ) ^ (N + 1) * ((N : ℂ) + 1) := by
    rw [hsum 2, hsum2 N]
  have hM2_ne : regMom (asymSharp N) Real.pi 2 ≠ 0 := by
    rw [hM2]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by
      have : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      exact_mod_cast this.ne')
  exact ⟨hM0, hM1, hM2, hM2_ne⟩

/-- **Off-center sharp cutoff converges to the WRONG limit at `γ = π` (Model 1 & Model 2):**
for EVERY `N : ℕ`, `asymSharp N` at `γ = π` has `M_0 = 0` and `M_1 / M_2 = 1`, so:
- Model 1 (`1 ≤ P1, 0 < β`): inner limit is `windowOpenExp P1 β 0 (expObs c) * (1 - cSum c / (π β))`
  for every `N`, hence the outer `N → ∞` limit exists and differs from `windowOpenExp P1 β 0 (expObs c)`
  whenever `cSum c ≠ 0`;
- Model 2 (finite 2nd moments, `2 V_1 - V_0 ≠ 0`): inner limit is `(2 U_1 - U_0) / (2 V_1 - V_0)` for
  every `N`, hence the outer `N → ∞` limit exists and differs from `U_0 / V_0` whenever
  `V_0 ≠ 0` and `U_1 V_0 ≠ U_0 V_1`. -/
theorem part3_asymSharp_pi_wrong_limit_lattice {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (c : Fin P1 → ℂ) :
    (∀ N : ℕ, Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β Real.pi (asymSharp N) (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c) * (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ)))))) ∧
    (cSum c ≠ 0 →
      windowOpenExp P1 β 0 (expObs c) * (1 - cSum c / ((Real.pi : ℂ) * (β : ℂ))) ≠
        windowOpenExp P1 β 0 (expObs c)) := by
  constructor
  · intro N
    obtain ⟨hM0, hM1, hM2, hM2_ne⟩ := asymSharp_moments_at_pi N
    have h := part1b_lattice_tendsto hP1 hβ Real.pi (asymSharp_nonneg N) (asymSharp_summable N)
      (asymSharp_summable_sq N) hM0 hM2_ne c
    have hrat : regMom (asymSharp N) Real.pi 1 / regMom (asymSharp N) Real.pi 2 = 1 := by
      rw [hM1, hM2, div_self (by rwa [← hM2])]
    simpa [hrat] using h
  · intro hS heq
    have hopen_ne : windowOpenExp P1 β 0 (expObs c) ≠ 0 := by
      rw [windowOpenExp_expObs P1 hβ 0 c]; exact Complex.exp_ne_zero _
    have hsub : windowOpenExp P1 β 0 (expObs c) * (cSum c / ((Real.pi : ℂ) * (β : ℂ))) = 0 := by
      linear_combination -heq
    have hdiv0 : cSum c / ((Real.pi : ℂ) * (β : ℂ)) = 0 := (mul_eq_zero.mp hsub).resolve_left hopen_ne
    have hden_ne : (Real.pi : ℂ) * (β : ℂ) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hβ.ne')
    exact hS ((div_eq_zero_iff.mp hdiv0).resolve_right hden_ne)

theorem part3_asymSharp_pi_wrong_limit_bessel
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖))
    (hu_m2 : Summable (fun j : ℤ => ‖u j‖ * (j : ℝ) ^ 2))
    (hv : Summable (fun j => ‖v j‖))
    (hv_m2 : Summable (fun j : ℤ => ‖v j‖ * (j : ℝ) ^ 2))
    (hden : 2 * localMom v 1 - localMom v 0 ≠ 0) :
    (∀ N : ℕ, Tendsto (fun x : ℝ => besselExpReg x Real.pi (asymSharp N) u v) atTop
      (𝓝 ((2 * localMom u 1 - localMom u 0) / (2 * localMom v 1 - localMom v 0)))) ∧
    (localMom v 0 ≠ 0 → localMom u 1 * localMom v 0 ≠ localMom u 0 * localMom v 1 →
      (2 * localMom u 1 - localMom u 0) / (2 * localMom v 1 - localMom v 0) ≠
        localMom u 0 / localMom v 0) := by
  constructor
  · intro N
    obtain ⟨hM0, hM1, hM2, hM2_ne⟩ := asymSharp_moments_at_pi N
    have hD1 : regMom (asymSharp N) Real.pi 1 * localMom v 1 -
        (1 / 2 : ℂ) * regMom (asymSharp N) Real.pi 2 * localMom v 0 ≠ 0 := by
      have hfac : regMom (asymSharp N) Real.pi 1 * localMom v 1 -
          (1 / 2 : ℂ) * regMom (asymSharp N) Real.pi 2 * localMom v 0 =
          (1 / 2 : ℂ) * regMom (asymSharp N) Real.pi 2 * (2 * localMom v 1 - localMom v 0) := by
        rw [hM1, hM2]; ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hM2_ne) hden
    have h := part1b_bessel_tendsto Real.pi (asymSharp_nonneg N) (asymSharp_summable N)
      (asymSharp_summable_sq N) hu hu_m2 hv hv_m2 hM0 hD1
    have hval : (regMom (asymSharp N) Real.pi 1 * localMom u 1 -
          (1 / 2 : ℂ) * regMom (asymSharp N) Real.pi 2 * localMom u 0) /
        (regMom (asymSharp N) Real.pi 1 * localMom v 1 -
          (1 / 2 : ℂ) * regMom (asymSharp N) Real.pi 2 * localMom v 0) =
        (2 * localMom u 1 - localMom u 0) / (2 * localMom v 1 - localMom v 0) := by
      have hM12 : regMom (asymSharp N) Real.pi 1 = regMom (asymSharp N) Real.pi 2 := by rw [hM1, hM2]
      rw [hM12]; field_simp [hM2_ne, hden]
    rwa [hval] at h
  · intro hV0 hdet heq
    field_simp [hden, hV0] at heq
    apply hdet
    linear_combination (1 / 2 : ℂ) * heq

/-! ## Section 5A: Part (4) — Joint Gaussian Width Scaling in Model 1 (2D Lattice) -/

/-- Effective interpolating angle-suppression factor `κ(α, β) = 4 π² β α / (1 + 4 π² β α)`. -/
def kappaEff (α β : ℝ) : ℝ :=
  (4 * Real.pi ^ 2 * β * α) / (1 + 4 * Real.pi ^ 2 * β * α)

/-- Finite-volume angle-suppression factor `κ_M(β, σ) = 4 π² β σ² / (M + 4 π² β σ²)`. -/
def kappaFin (M : ℕ) (β σ : ℝ) : ℝ :=
  (4 * Real.pi ^ 2 * β * σ ^ 2) / ((M : ℝ) + 4 * Real.pi ^ 2 * β * σ ^ 2)

/-- Finite-volume dual Gaussian width parameter `C_M(β, σ) = M σ² / (2 (M + 4 π² β σ²))`. -/
def cGauss (M : ℕ) (β σ : ℝ) : ℝ :=
  ((M : ℝ) * σ ^ 2) / (2 * ((M : ℝ) + 4 * Real.pi ^ 2 * β * σ ^ 2))

lemma kappaFin_bounds {M : ℕ} (hM : 1 ≤ M) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    0 < kappaFin M β σ ∧ kappaFin M β σ < 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  unfold kappaFin
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

lemma cGauss_pos {M : ℕ} (hM : 1 ≤ M) {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) :
    0 < cGauss M β σ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  unfold cGauss; positivity

/-- **Exact finite-`M` dual-mode Poisson identity for Model 1 with Gaussian regulator `gaussReg σ`:**
for `1 ≤ P1, 1 ≤ P2, 0 < β, 0 < σ, γ : ℝ, c : Fin P1 → ℂ`, letting `M = P1 + P2`,
`κ = kappaFin M β σ`, `C = cGauss M β σ`:
`EWindowReg P1 P2 β γ (gaussReg σ) (expObs c)` equals
`exp(T / (2 β) - (1 - κ) S² / (2 β M)) * (∑'_m exp(-C (γ + 2π m)²) exp(i κ (γ + 2π m) S / (2π β))) / (∑'_m exp(-C (γ + 2π m)²))`. -/
theorem EWindowReg_gauss_eq_dual {P1 P2 : ℕ} (hP1 : 1 ≤ P1) (hP2 : 1 ≤ P2)
    {β σ : ℝ} (hβ : 0 < β) (hσ : 0 < σ) (γ : ℝ) (c : Fin P1 → ℂ) :
    let M : ℕ := P1 + P2
    let κ : ℝ := kappaFin M β σ
    let C : ℝ := cGauss M β σ
    EWindowReg P1 P2 β γ (gaussReg σ) (expObs c) =
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          ((1 - κ : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * (M : ℂ))) *
        ((∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * cSum c)) /
         (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ))) := by
  intro M κ C
  have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; exact_mod_cast (by omega : 0 < P1 + P2)
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hMne
  have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hdenR : (M : ℝ) + 4 * Real.pi ^ 2 * β * σ ^ 2 ≠ 0 := by positivity
  -- Apply `Complex.tsum_exp_neg_quadratic` to `∑'_q gaussReg σ q * exp(i γ q) * exp(latExpArg M β S q)`
  let bR : ℝ := 2 * Real.pi * β / (M : ℝ) + 1 / (2 * Real.pi * σ ^ 2)
  have hbR : 0 < bR := by dsimp only [bR]; positivity
  have hpois_S : ∀ S : ℂ,
      (∑' q : ℤ, (gaussReg σ q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg M β S q)) =
      (1 / (bR : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp (((4 * Real.pi ^ 2 * C / (M : ℝ) ^ 2 : ℝ) : ℂ) * S ^ 2) *
        (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) := by
    intro S
    let aC : ℂ := Complex.I * ((γ / (2 * Real.pi) : ℝ) : ℂ) + S / (M : ℂ)
    have hb_re : 0 < ((bR : ℂ)).re := by simpa using hbR
    have hpois := Complex.tsum_exp_neg_quadratic hb_re aC
    have hLHS : (∑' q : ℤ, (gaussReg σ q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg M β S q)) =
        ∑' q : ℤ, Complex.exp (-(Real.pi : ℂ) * (bR : ℂ) * (q : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * aC * (q : ℂ)) := by
      refine tsum_congr fun q => ?_
      unfold gaussReg latExpArg
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hq1 : -(Real.pi : ℂ) * (bR : ℂ) * (q : ℂ) ^ 2 =
          (((-(q : ℝ) ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ)) +
          (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / (M : ℂ)) := by
        have hr : -Real.pi * bR * (q : ℝ) ^ 2 =
            -((q : ℝ) ^ 2) / (2 * σ ^ 2) + -(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / (M : ℝ) := by
          dsimp only [bR]; field_simp [Real.pi_ne_zero, hσ.ne', hMne]; ring
        rw [show (-(Real.pi : ℂ) * (bR : ℂ) * (q : ℂ) ^ 2) = (((-Real.pi * bR * (q : ℝ) ^ 2 : ℝ) : ℂ)) by
          push_cast; rfl, hr]
        push_cast; ring
      have hq2 : 2 * (Real.pi : ℂ) * aC * (q : ℂ) =
          Complex.I * (γ : ℂ) * (q : ℂ) + 2 * (Real.pi : ℂ) * S * (q : ℂ) / (M : ℂ) := by
        dsimp only [aC]; push_cast; field_simp [hpiC, hMC]
      rw [hq1, hq2]; ring
    rw [hLHS, hpois, mul_assoc]
    apply congrArg ((1 / (bR : ℂ) ^ (1 / 2 : ℂ)) * ·)
    rw [← tsum_mul_left]
    let F : ℤ → ℂ := fun n => Complex.exp (-(Real.pi : ℂ) / (bR : ℂ) * ((n : ℂ) + Complex.I * aC) ^ 2)
    change (∑' n : ℤ, F n) = _
    rw [← negIntEquiv.tsum_eq F]
    refine tsum_congr fun m => ?_
    dsimp only [F, negIntEquiv, Equiv.coe_fn_mk]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hdivR : -Real.pi / bR = -(4 * Real.pi ^ 2 * C) := by
      dsimp only [bR, C, cGauss]
      field_simp [Real.pi_ne_zero, hσ.ne', hMne, hdenR]; ring
    have hdivC : -(Real.pi : ℂ) / (bR : ℂ) = (((-(4 * Real.pi ^ 2 * C) : ℝ) : ℂ)) := by
      rw [← hdivR]; push_cast; rfl
    have hIa : Complex.I * aC = (((-(γ / (2 * Real.pi)) : ℝ) : ℂ)) + Complex.I * S / (M : ℂ) := by
      dsimp only [aC]
      rw [mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul, Complex.ofReal_neg]; ring
    have hκC : 4 * Real.pi * C / (M : ℝ) = κ / (2 * Real.pi * β) := by
      dsimp only [C, κ, cGauss, kappaFin]
      field_simp [Real.pi_ne_zero, hβ.ne', hMne, hdenR]
    rw [hdivC, hIa]
    -- Expand `-(4 π^2 C) * (-m - γ/(2π) + i S / M)^2`
    have hlin : (((-m : ℤ) : ℂ) + ((-(γ / (2 * Real.pi)) : ℝ) : ℂ) + Complex.I * S / (M : ℂ)) =
        (-((((γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi) : ℝ) : ℂ))) + Complex.I * S / (M : ℂ) := by
      have hr : -(m : ℝ) + -(γ / (2 * Real.pi)) = -((γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi)) := by
        field_simp [Real.pi_ne_zero]; ring
      have hC : (((-m : ℤ) : ℂ) + ((-(γ / (2 * Real.pi)) : ℝ) : ℂ)) =
          (((-(m : ℝ) + -(γ / (2 * Real.pi)) : ℝ) : ℂ)) := by push_cast; rfl
      rw [hC, hr]; push_cast; ring
    have hsq_exp : (((-(4 * Real.pi ^ 2 * C) : ℝ) : ℂ)) *
        ((((-m : ℤ) : ℂ) + (((-(γ / (2 * Real.pi)) : ℝ) : ℂ) + Complex.I * S / (M : ℂ))) ^ 2) =
        (((4 * Real.pi ^ 2 * C / (M : ℝ) ^ 2 : ℝ) : ℂ) * S ^ 2) +
        (((-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2 : ℝ) : ℂ) +
          Complex.I * (((4 * Real.pi * C / (M : ℝ) * (γ + 2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) * S) := by
      rw [← add_assoc, hlin]
      push_cast
      field_simp [hpiC, hMC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsq_exp]
    have hκ_term : (4 * Real.pi * C / (M : ℝ) * (γ + 2 * Real.pi * (m : ℝ))) =
        κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) := by
      rw [hκC]; ring
    rw [hκ_term]
  rw [EWindowReg_expObs_eq hP1 hP2 hβ γ (gaussReg σ) c, hpois_S (cSum c), hpois_S 0]
  have hcpow_ne : (1 / (bR : ℂ) ^ (1 / 2 : ℂ)) ≠ 0 := by
    refine div_ne_zero one_ne_zero ?_
    rw [show (1 / 2 : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hbR.le]
    exact_mod_cast (Real.rpow_pos_of_pos hbR _).ne'
  simp only [zero_pow two_ne_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [mul_assoc (1 / (bR : ℂ) ^ (1 / 2 : ℂ)), mul_div_mul_left _ _ hcpow_ne,
    mul_div_assoc, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have hcoeff : 4 * Real.pi ^ 2 * C / (M : ℝ) ^ 2 - 1 / (2 * β * (M : ℝ)) =
      -(1 - κ) / (2 * β * (M : ℝ)) := by
    dsimp only [C, κ, cGauss, kappaFin]
    field_simp [hβ.ne', hMne, hdenR]; ring
  have hcoeffC : (((4 * Real.pi ^ 2 * C / (M : ℝ) ^ 2 : ℝ) : ℂ)) - 1 / (2 * (β : ℂ) * (M : ℂ)) =
      -(((1 - κ : ℝ) : ℂ)) / (2 * (β : ℂ) * (M : ℂ)) := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hcoeff
    push_cast at this ⊢; exact this
  calc cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * (M : ℂ)) +
        (((4 * Real.pi ^ 2 * C / (M : ℝ) ^ 2 : ℝ) : ℂ)) * (cSum c) ^ 2
      = cSqSum c / (2 * (β : ℂ)) +
          ((((4 * Real.pi ^ 2 * C / (M : ℝ) ^ 2 : ℝ) : ℂ)) - 1 / (2 * (β : ℂ) * (M : ℂ))) * (cSum c) ^ 2 := by
          ring
    _ = cSqSum c / (2 * (β : ℂ)) +
          (-(((1 - κ : ℝ) : ℂ)) / (2 * (β : ℂ) * (M : ℂ))) * (cSum c) ^ 2 := by rw [hcoeffC]
    _ = cSqSum c / (2 * (β : ℂ)) - (((1 - κ : ℝ) : ℂ)) * (cSum c) ^ 2 / (2 * (β : ℂ) * (M : ℂ)) := by ring

/-- Helper: for `0 < β`, Model 1 dual-mode ratio converges when `C_n → +∞` and `κ_n → κ_*`
(with eventually `|κ_n| ≤ 1`) on non-cut angles (`wrap γ < π`). -/
lemma part4_lattice_dual_ratio_noncut {β : ℝ} (hβ : 0 < β) {γ : ℝ} (hnc : wrap γ < Real.pi)
    {C κ : ℕ → ℝ} {κStar : ℝ}
    (hC_atTop : Tendsto C atTop atTop) (hκ_lim : Tendsto κ atTop (𝓝 κStar))
    (hκ_bd : ∀ᶠ n in atTop, |κ n| ≤ 1) (S : ℂ) :
    Tendsto (fun n : ℕ =>
      (∑' m : ℤ, (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ n * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) /
      (∑' m : ℤ, (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ))) atTop
      (𝓝 (Complex.exp (Complex.I * ((κStar * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * S))) := by
  obtain ⟨k0, hk0⟩ := wrap_sub_eq_int_mul γ
  have hlo : -Real.pi < wrap γ := wrap_gt_neg_pi γ
  -- Shift `m = j - k0` so `γ + 2 π m = wrap γ + 2 π j`
  let shiftEquiv : ℤ ≃ ℤ := Equiv.subRight k0
  have hshift_arg : ∀ j : ℤ, γ + 2 * Real.pi * ((j - k0 : ℤ) : ℝ) = wrap γ + 2 * Real.pi * (j : ℝ) := fun j => by
    push_cast; linarith
  -- Quadratic gap: for every `j : ℤ`, `(wrap γ + 2 π j)^2 - (wrap γ)^2 ≥ δ * j^2` where `δ = 4 π (π - |wrap γ|) > 0`
  let δ : ℝ := 4 * Real.pi * (Real.pi - |wrap γ|)
  have hδ : 0 < δ := by
    have habs : |wrap γ| < Real.pi := abs_lt.mpr ⟨hlo, hnc⟩
    dsimp only [δ]; nlinarith [Real.pi_pos]
  have hgap : ∀ j : ℤ, δ * (j : ℝ) ^ 2 ≤ (wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
        have : (1 : ℤ) ≤ |j| := by rw [le_abs]; omega
        exact_mod_cast this
      have hlin : -(|wrap γ| * |(j : ℝ)|) ≤ wrap γ * (j : ℝ) := by
        have := neg_abs_le (wrap γ * (j : ℝ))
        rwa [abs_mul] at this
      have hsq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
        nlinarith [sq_abs (j : ℝ), hj1]
      dsimp only [δ]
      have hexp : (wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2 =
          4 * Real.pi * (wrap γ * (j : ℝ)) + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by ring
      rw [hexp]
      have h1 : -(4 * Real.pi * |wrap γ| * |(j : ℝ)|) ≤ 4 * Real.pi * (wrap γ * (j : ℝ)) := by
        nlinarith [Real.pi_pos, hlin]
      have h2 : 4 * Real.pi * |wrap γ| * |(j : ℝ)| ≤ 4 * Real.pi * |wrap γ| * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith
  -- Show for any `W : ℂ` (used at `W = S` and `W = 0`), normalized sum converges to `exp(i κ* (wrap γ) W / (2π β))`
  have hnorm_sum : ∀ W : ℂ,
      Tendsto (fun n : ℕ =>
        ∑' j : ℤ, (Real.exp (-C n * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W))
        atTop (𝓝 (Complex.exp (Complex.I * ((κStar * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * W))) := by
    intro W
    -- Pick `C0 > 0` large enough that `C0 * δ / 2 ≥ 1` and `|W.im| / β ≤ C0 * δ / 2`
    let C0 : ℝ := max (2 / δ) (2 * (|W.im| / β + 1) / δ)
    have hC0 : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hC0_bd : |W.im| / β + 1 ≤ C0 * δ / 2 := by
      have h1 : 2 * (|W.im| / β + 1) / δ ≤ C0 := le_max_right _ _
      rw [div_le_iff₀ hδ] at h1; linarith
    let bound : ℤ → ℝ := fun j =>
      Real.exp (|W.im| * |wrap γ| / (2 * Real.pi * β)) * Real.exp (-(j : ℝ) ^ 2)
    have hbound : Summable bound := (summable_exp_neg_mul_int_sq zero_lt_one).congr (fun j => by simp) |>.mul_left _
    have hlim_val : (∑' j : ℤ, if j = 0 then
          Complex.exp (Complex.I * ((κStar * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * W) else 0) =
        Complex.exp (Complex.I * ((κStar * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * W) :=
      tsum_ite_eq 0 _
    rw [← hlim_val]
    refine tendsto_tsum_of_dominated_convergence hbound (fun j => ?_) ?_
    · split_ifs with hj
      · subst hj
        simp only [Int.cast_zero, mul_zero, add_zero, sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]
        have harg : Tendsto (fun n : ℕ =>
            Complex.I * ((κ n * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * W) atTop
            (𝓝 (Complex.I * ((κStar * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * W)) := by
          have hr : Tendsto (fun n : ℕ => κ n * wrap γ / (2 * Real.pi * β)) atTop
              (𝓝 (κStar * wrap γ / (2 * Real.pi * β))) :=
            (hκ_lim.mul_const _).div_const _
          have hC := (Complex.continuous_ofReal.tendsto _).comp hr
          simpa [Function.comp_def] using (hC.const_mul Complex.I).mul_const W
        simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp harg
      · -- For `j ≠ 0`, norm is bounded by `exp(-C n * δ j^2) * exp(const) → 0`
        have hjpos : (0 : ℝ) < δ * (j : ℝ) ^ 2 := by
          have hjne : (j : ℝ) ≠ 0 := by exact_mod_cast hj
          positivity
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hzero : Tendsto (fun n : ℕ =>
            Real.exp (|W.im| * (|wrap γ| + 2 * Real.pi * |(j : ℝ)|) / (2 * Real.pi * β)) *
              Real.exp (-(C n * (δ * (j : ℝ) ^ 2)))) atTop (𝓝 0) := by
          have htoInf : Tendsto (fun n : ℕ => C n * (δ * (j : ℝ) ^ 2)) atTop atTop :=
            hC_atTop.atTop_mul_const hjpos
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp htoInf).const_mul _
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
        filter_upwards [hκ_bd, hC_atTop.eventually_ge_atTop 0] with n hκn hCn
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
        have hre : (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re ≤
            |W.im| * (|wrap γ| + 2 * Real.pi * |(j : ℝ)|) / (2 * Real.pi * β) := by
          have hcalc : (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re =
              -(κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β)) * W.im := by
            rw [show Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W =
              (((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ)) * (Complex.I * W) by ring,
              Complex.re_ofReal_mul, Complex.I_mul_re]
            ring
          rw [hcalc]
          calc -(κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β)) * W.im
              ≤ |-(κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β)) * W.im| := le_abs_self _
            _ = |κ n| * |wrap γ + 2 * Real.pi * (j : ℝ)| / (2 * Real.pi * β) * |W.im| := by
                rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * β)]
            _ ≤ 1 * (|wrap γ| + 2 * Real.pi * |(j : ℝ)|) / (2 * Real.pi * β) * |W.im| := by
                gcongr
                calc |wrap γ + 2 * Real.pi * (j : ℝ)|
                    ≤ |wrap γ| + |2 * Real.pi * (j : ℝ)| := abs_add_le _ _
                  _ = |wrap γ| + 2 * Real.pi * |(j : ℝ)| := by
                      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            _ = |W.im| * (|wrap γ| + 2 * Real.pi * |(j : ℝ)|) / (2 * Real.pi * β) := by ring
        have hexp1 : Real.exp (-C n * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) ≤
            Real.exp (-(C n * (δ * (j : ℝ) ^ 2))) := by
          refine Real.exp_le_exp.mpr ?_
          have hg := hgap j; nlinarith
        calc Real.exp (-C n * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) *
              Real.exp (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re
            ≤ Real.exp (-(C n * (δ * (j : ℝ) ^ 2))) *
              Real.exp (|W.im| * (|wrap γ| + 2 * Real.pi * |(j : ℝ)|) / (2 * Real.pi * β)) :=
              mul_le_mul hexp1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = _ := mul_comm _ _
    · filter_upwards [hκ_bd, hC_atTop.eventually_ge_atTop C0] with n hκn hCn j
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
      have hre : (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re ≤
          |W.im| * |wrap γ| / (2 * Real.pi * β) + (|W.im| / β) * |(j : ℝ)| := by
        have hcalc : (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re =
            -(κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β)) * W.im := by
          rw [show Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W =
            (((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ)) * (Complex.I * W) by ring,
            Complex.re_ofReal_mul, Complex.I_mul_re]
          ring
        rw [hcalc]
        calc -(κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β)) * W.im
            ≤ |-(κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β)) * W.im| := le_abs_self _
          _ = |κ n| * |wrap γ + 2 * Real.pi * (j : ℝ)| / (2 * Real.pi * β) * |W.im| := by
              rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * β)]
          _ ≤ 1 * (|wrap γ| + 2 * Real.pi * |(j : ℝ)|) / (2 * Real.pi * β) * |W.im| := by
              gcongr
              calc |wrap γ + 2 * Real.pi * (j : ℝ)|
                  ≤ |wrap γ| + |2 * Real.pi * (j : ℝ)| := abs_add_le _ _
                _ = |wrap γ| + 2 * Real.pi * |(j : ℝ)| := by
                    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          _ = |W.im| * |wrap γ| / (2 * Real.pi * β) + (|W.im| / β) * |(j : ℝ)| := by
              field_simp [Real.pi_ne_zero, hβ.ne']
      have habs_le_sq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
        by_cases hj : j = 0
        · subst hj; simp
        · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
            have : (1 : ℤ) ≤ |j| := by rw [le_abs]; omega
            exact_mod_cast this
          nlinarith [sq_abs (j : ℝ), hj1]
      dsimp only [bound]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hg := hgap j
      have hCn0 : 0 ≤ C n := le_trans hC0.le hCn
      have h1 : -C n * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2) ≤ -C0 * δ * (j : ℝ) ^ 2 := by
        have hmul : C0 * (δ * (j : ℝ) ^ 2) ≤ C n * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2) :=
          mul_le_mul hCn hg (by positivity) hCn0
        linarith
      have h2 : (|W.im| / β) * |(j : ℝ)| ≤ (|W.im| / β) * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left habs_le_sq (by positivity)
      have h3 : (|W.im| / β + 1) * (j : ℝ) ^ 2 ≤ (C0 * δ / 2) * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hC0_bd (sq_nonneg (j : ℝ))
      have h4 : 0 ≤ C0 * δ * (j : ℝ) ^ 2 := by positivity
      linarith
  have hdiv := (hnorm_sum S).div (hnorm_sum 0) (by simp)
  simp only [mul_zero, Complex.exp_zero, mul_one, div_one] at hdiv
  refine hdiv.congr fun n => ?_
  dsimp only [Pi.div_apply]
  have hexp_ne : (Real.exp (-C n * (wrap γ) ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  -- Reindex both `tsum`s by `shiftEquiv` and multiply top & bottom by `exp(-C n * (wrap γ)^2)`
  have hrew : ∀ W : ℂ,
      (∑' m : ℤ, (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ n * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W)) =
      (Real.exp (-C n * (wrap γ) ^ 2) : ℂ) *
        ∑' j : ℤ, (Real.exp (-C n * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((κ n * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W) := by
    intro W
    let G : ℤ → ℂ := fun m => (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((κ n * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W)
    change (∑' m : ℤ, G m) = _
    rw [← shiftEquiv.tsum_eq G, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [G, shiftEquiv, Equiv.subRight_apply]
    rw [hshift_arg j, ← mul_assoc (Real.exp (-C n * (wrap γ) ^ 2) : ℂ), ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hrew0 := hrew 0
  simp only [mul_zero, Complex.exp_zero, mul_one] at hrew0
  rw [hrew S, hrew0, mul_div_mul_left _ _ hexp_ne]

/-- **Part (4) Model 1 — Non-cut finite scaling (`σ(P2)² / P2 → α ∈ (0, ∞)`, `wrap γ < π`):**
for `1 ≤ P1, 0 < β`, positive sequence `σ : ℕ → ℝ` with `σ(P2)² / P2 → α > 0`, and any `γ` with
`wrap γ < π` (i.e., `γ ∉ π + 2 π ℤ`), `EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c)`
converges to `windowOpenExp P1 β (kappaEff α β * wrap γ) (expObs c)`. -/
theorem part4_lattice_gauss_noncut_finite {P1 : ℕ} (hP1 : 1 ≤ P1) {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    {γ : ℝ} (hnc : wrap γ < Real.pi) {σ : ℕ → ℝ} (hσ_pos : ∀ P2, 0 < σ P2)
    (hscale : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / (P2 : ℝ)) atTop (𝓝 α)) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β (kappaEff α β * wrap γ) (expObs c))) := by
  have hratio_M : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 α) := by
    have hMdiv : Tendsto (fun P2 : ℕ => (P2 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun P2 : ℕ => 1 - (P1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1)))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      have hM : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
      push_cast; field_simp [hM]; ring
    have hmul := hscale.mul hMdiv
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hP2ne : (P2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P2).ne'
    have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    field_simp [hP2ne, hMne]
  have hκ_lim : Tendsto (fun P2 : ℕ => kappaFin (P1 + P2) β (σ P2)) atTop (𝓝 (kappaEff α β)) := by
    unfold kappaEff
    have hnum : Tendsto (fun P2 : ℕ => 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)))
        atTop (𝓝 (4 * Real.pi ^ 2 * β * α)) := hratio_M.const_mul _
    have hden : Tendsto (fun P2 : ℕ => 1 + 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)))
        atTop (𝓝 (1 + 4 * Real.pi ^ 2 * β * α)) := tendsto_const_nhds.add hnum
    have hdiv := hnum.div hden (by positivity)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    dsimp only [Pi.div_apply]; unfold kappaFin
    have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    field_simp [hMne]
  have hC_atTop : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2)) atTop atTop := by
    have hCdiv : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ)) atTop
        (𝓝 (α / (2 * (1 + 4 * Real.pi ^ 2 * β * α)))) := by
      have hden : Tendsto (fun P2 : ℕ => 2 * (1 + 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ))))
          atTop (𝓝 (2 * (1 + 4 * Real.pi ^ 2 * β * α))) :=
        (tendsto_const_nhds.add (hratio_M.const_mul _)).const_mul 2
      have hdiv := hratio_M.div hden (by positivity)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      dsimp only [Pi.div_apply]; unfold cGauss
      have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
      field_simp [hMne]
    have hpos : 0 < α / (2 * (1 + 4 * Real.pi ^ 2 * β * α)) := by positivity
    have hlt : α / (4 * (1 + 4 * Real.pi ^ 2 * β * α)) < α / (2 * (1 + 4 * Real.pi ^ 2 * β * α)) := by
      have hDne : 1 + 4 * Real.pi ^ 2 * β * α ≠ 0 := by positivity
      have heq : α / (4 * (1 + 4 * Real.pi ^ 2 * β * α)) =
          (1 / 2) * (α / (2 * (1 + 4 * Real.pi ^ 2 * β * α))) := by field_simp [hDne]; ring
      linarith
    have hev : ∀ᶠ P2 : ℕ in atTop,
        (α / (4 * (1 + 4 * Real.pi ^ 2 * β * α))) ≤ cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ) :=
      hCdiv.eventually (Ici_mem_nhds hlt)
    have hgrow : Tendsto (fun P2 : ℕ =>
        (α / (4 * (1 + 4 * Real.pi ^ 2 * β * α))) * ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [hev, eventually_ge_atTop 1] with P2 h1 hP2
    have hMpos : (0 : ℝ) < ((P1 + P2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P1 + P2)
    rwa [le_div_iff₀ hMpos] at h1
  have hκ_bd : ∀ᶠ P2 : ℕ in atTop, |kappaFin (P1 + P2) β (σ P2)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hb := kappaFin_bounds (by omega : 1 ≤ P1 + P2) hβ (hσ_pos P2)
    rw [abs_of_pos hb.1]; exact hb.2.le
  have hratio := part4_lattice_dual_ratio_noncut hβ hnc hC_atTop hκ_lim hκ_bd (cSum c)
  have hpref : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))))) := by
    have h0 : Tendsto (fun P2 : ℕ =>
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P2 : ℕ => ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ)) atTop
          (𝓝 ((1 - kappaEff α β : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (1 - kappaEff α β)).comp (tendsto_const_nhds.sub hκ_lim)
      have h2 : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
        (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
      have hm := h1.mul h2
      rw [mul_zero] at hm
      refine hm.congr fun P2 => by ring
    have hs := (tendsto_const_nhds (x := cSqSum c / (2 * (β : ℂ)))).sub h0
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hs
  have htot := hpref.mul hratio
  rw [← Complex.exp_add] at htot
  have hopen : Complex.exp (cSqSum c / (2 * (β : ℂ)) +
      Complex.I * ((kappaEff α β * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * cSum c) =
      windowOpenExp P1 β (kappaEff α β * wrap γ) (expObs c) := by
    rw [windowOpenExp_expObs P1 hβ (kappaEff α β * wrap γ) c]
    congr 1; push_cast; ring
  rw [hopen] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P2 hP2
  exact (EWindowReg_gauss_eq_dual hP1 hP2 hβ (hσ_pos P2) γ c).symm

/-- **Part (4) Model 1 — Non-cut supercritical scaling (`σ(P2)² / P2 → +∞`, `wrap γ < π`):**
for `1 ≤ P1, 0 < β`, positive `σ : ℕ → ℝ` with `σ(P2)² / P2 → +∞`, and any `γ` with
`wrap γ < π`, `EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c)` converges to the full
Order-1 open-window expectation `windowOpenExp P1 β (wrap γ) (expObs c)`. -/
theorem part4_lattice_gauss_noncut_infty {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    {γ : ℝ} (hnc : wrap γ < Real.pi) {σ : ℕ → ℝ} (hσ_pos : ∀ P2, 0 < σ P2)
    (hscale : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / (P2 : ℝ)) atTop atTop) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β (wrap γ) (expObs c))) := by
  have hinv_ratio : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2) atTop (𝓝 0) := by
    have hP2_inv : Tendsto (fun P2 : ℕ => (P2 : ℝ) / (σ P2) ^ 2) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hscale).congr fun P2 => by simp [inv_div]
    have hMdiv : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) / (P2 : ℝ)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun P2 : ℕ => (P1 : ℝ) / (P2 : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      have hP2ne : (P2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P2).ne'
      push_cast; field_simp [hP2ne]
    have hm := hMdiv.mul hP2_inv
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hP2ne : (P2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P2).ne'
    field_simp [hP2ne]
  have hκ_lim : Tendsto (fun P2 : ℕ => kappaFin (P1 + P2) β (σ P2)) atTop (𝓝 1) := by
    have hden : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β)
        atTop (𝓝 (0 + 4 * Real.pi ^ 2 * β)) := hinv_ratio.add tendsto_const_nhds
    rw [zero_add] at hden
    have hdiv := (tendsto_const_nhds (x := 4 * Real.pi ^ 2 * β)).div hden (by positivity)
    rw [div_self (by positivity)] at hdiv
    refine hdiv.congr fun P2 => ?_
    dsimp only [Pi.div_apply]; unfold kappaFin
    have hσne : (σ P2) ^ 2 ≠ 0 := pow_ne_zero 2 (hσ_pos P2).ne'
    have hden_eq : ((P1 + P2 : ℕ) : ℝ) + 4 * Real.pi ^ 2 * β * (σ P2) ^ 2 =
        (σ P2) ^ 2 * (((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β) := by
      rw [mul_add, mul_div_cancel₀ _ hσne]; ring
    rw [hden_eq]; field_simp [(hσ_pos P2).ne']
  have hC_atTop : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2)) atTop atTop := by
    have hCdiv : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ)) atTop
        (𝓝 (1 / (8 * Real.pi ^ 2 * β))) := by
      have hden : Tendsto (fun P2 : ℕ => 2 * (((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β))
          atTop (𝓝 (2 * (0 + 4 * Real.pi ^ 2 * β))) :=
        (hinv_ratio.add tendsto_const_nhds).const_mul 2
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)
      have hv : 1 / (2 * (0 + 4 * Real.pi ^ 2 * β)) = 1 / (8 * Real.pi ^ 2 * β) := by ring
      rw [hv] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      dsimp only [Pi.div_apply]; unfold cGauss
      have hσne : (σ P2) ^ 2 ≠ 0 := pow_ne_zero 2 (hσ_pos P2).ne'
      have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
      have hden_eq : ((P1 + P2 : ℕ) : ℝ) + 4 * Real.pi ^ 2 * β * (σ P2) ^ 2 =
          (σ P2) ^ 2 * (((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β) := by
        rw [mul_add, mul_div_cancel₀ _ hσne]; ring
      rw [hden_eq]
      field_simp [(hσ_pos P2).ne', hMne]
    have hev : ∀ᶠ P2 : ℕ in atTop,
        (1 / (16 * Real.pi ^ 2 * β)) ≤ cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ) :=
      hCdiv.eventually (Ici_mem_nhds (by
        have hpos : 0 < 8 * Real.pi ^ 2 * β := by positivity
        have hlt : 8 * Real.pi ^ 2 * β < 16 * Real.pi ^ 2 * β := by linarith
        exact one_div_lt_one_div_of_lt hpos hlt))
    have hgrow : Tendsto (fun P2 : ℕ =>
        (1 / (16 * Real.pi ^ 2 * β)) * ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [hev, eventually_ge_atTop 1] with P2 h1 hP2
    have hMpos : (0 : ℝ) < ((P1 + P2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P1 + P2)
    rwa [le_div_iff₀ hMpos] at h1
  have hκ_bd : ∀ᶠ P2 : ℕ in atTop, |kappaFin (P1 + P2) β (σ P2)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hb := kappaFin_bounds (by omega : 1 ≤ P1 + P2) hβ (hσ_pos P2)
    rw [abs_of_pos hb.1]; exact hb.2.le
  have hratio := part4_lattice_dual_ratio_noncut hβ hnc hC_atTop hκ_lim hκ_bd (cSum c)
  have hpref : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))))) := by
    have h0 : Tendsto (fun P2 : ℕ =>
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P2 : ℕ => ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ)) atTop (𝓝 0) := by
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hκ_lim)
      have h2 : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
        (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
      have hm := h1.mul h2
      rw [mul_zero] at hm
      refine hm.congr fun P2 => by ring
    have hs := (tendsto_const_nhds (x := cSqSum c / (2 * (β : ℂ)))).sub h0
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hs
  have htot := hpref.mul hratio
  rw [← Complex.exp_add] at htot
  have hopen : Complex.exp (cSqSum c / (2 * (β : ℂ)) +
      Complex.I * ((1 * wrap γ / (2 * Real.pi * β) : ℝ) : ℂ) * cSum c) =
      windowOpenExp P1 β (wrap γ) (expObs c) := by
    rw [windowOpenExp_expObs P1 hβ (wrap γ) c]
    congr 1; push_cast; ring
  rw [hopen] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P2 hP2
  exact (EWindowReg_gauss_eq_dual hP1 hP2 hβ (hσ_pos P2) γ c).symm

/-- Helper: for `0 < β`, Model 1 dual-mode ratio at the branch cut `γ = (2 k + 1) π` when
`C_n → +∞` and `κ_n → κ_*` (with eventually `|κ_n| ≤ 1`), converging to `Complex.cos (κ_* * S / (2 β))`
(rescaled denominator `exp(C_n π²) * ∑'_m exp(-C_n (γ + 2π m)²) → 2 > 0`). -/
lemma part4_lattice_dual_ratio_branch_cut {β : ℝ} (hβ : 0 < β) (k : ℤ)
    {C κ : ℕ → ℝ} {κStar : ℝ}
    (hC_atTop : Tendsto C atTop atTop) (hκ_lim : Tendsto κ atTop (𝓝 κStar))
    (hκ_bd : ∀ᶠ n in atTop, |κ n| ≤ 1) (S : ℂ) :
    let γ : ℝ := (2 * (k : ℝ) + 1) * Real.pi
    Tendsto (fun n : ℕ =>
      (∑' m : ℤ, (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ n * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) /
      (∑' m : ℤ, (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ))) atTop
      (𝓝 (Complex.cos (((κStar : ℂ) * S) / (2 * (β : ℂ))))) := by
  intro γ
  -- Shift `m = j - k` so `γ + 2 π m = (2 j + 1) π`, with tied minima `j = 0` (`+π`) and `j = -1` (`-π`)!
  let shiftEquiv : ℤ ≃ ℤ := Equiv.subRight k
  have hshift_arg : ∀ j : ℤ, γ + 2 * Real.pi * ((j - k : ℤ) : ℝ) = (2 * (j : ℝ) + 1) * Real.pi := fun j => by
    dsimp only [γ]; push_cast; ring
  -- Quadratic gap: for every `j ∉ {0, -1}`, `((2 j + 1) π)^2 - π^2 = 4 π^2 j (j + 1) ≥ 2 π^2 j^2`!
  have hgap_off : ∀ j : ℤ, j ≠ 0 → j ≠ -1 →
      2 * Real.pi ^ 2 * (j : ℝ) ^ 2 ≤ ((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2 := by
    intro j hj0 hj1
    have hfact : ((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2 =
        4 * Real.pi ^ 2 * ((j : ℝ) * ((j : ℝ) + 1)) := by ring
    rw [hfact]
    have hjj : (j : ℝ) ^ 2 ≤ 2 * ((j : ℝ) * ((j : ℝ) + 1)) := by
      have hcases : (1 : ℤ) ≤ j ∨ j ≤ -2 := by omega
      rcases hcases with h | h
      · have hR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
        nlinarith
      · have hR : (j : ℝ) ≤ -2 := by exact_mod_cast h
        nlinarith
    nlinarith [sq_nonneg Real.pi]
  have hgap_all : ∀ j : ℤ, 0 ≤ ((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2 := by
    intro j
    by_cases h0 : j = 0
    · subst h0; simp
    · by_cases h1 : j = -1
      · subst h1; ring_nf; exact le_rfl
      · exact le_trans (by positivity) (hgap_off j h0 h1)
  have hnorm_sum : ∀ W : ℂ,
      Tendsto (fun n : ℕ =>
        ∑' j : ℤ, (Real.exp (-C n * (((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) : ℝ) : ℂ) * W))
        atTop (𝓝 (Complex.exp (Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ)))) +
          Complex.exp (-Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ)))))) := by
    intro W
    let δ : ℝ := 2 * Real.pi ^ 2
    have hδ : 0 < δ := by positivity
    let C0 : ℝ := max (2 / δ) (2 * (|W.im| / β + 1) / δ)
    have hC0 : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hC0_bd : |W.im| / β + 1 ≤ C0 * δ / 2 := by
      have h1 : 2 * (|W.im| / β + 1) / δ ≤ C0 := le_max_right _ _
      rw [div_le_iff₀ hδ] at h1; linarith
    let bound : ℤ → ℝ := fun j =>
      Real.exp (|W.im| / (2 * β) + 2 * |W.im| / β + 1) * Real.exp (-(j : ℝ) ^ 2)
    have hbound : Summable bound :=
      (summable_exp_neg_mul_int_sq zero_lt_one).congr (fun j => by simp) |>.mul_left _
    let limF : ℤ → ℂ := fun j =>
      if j = 0 then Complex.exp (Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ))))
      else if j = -1 then Complex.exp (-Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ))))
      else 0
    have hlim_sum : (∑' j : ℤ, limF j) =
        Complex.exp (Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ)))) +
        Complex.exp (-Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ)))) := by
      rw [tsum_eq_sum (s := ({-1, 0} : Finset ℤ)) fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [limF, hj.1, hj.2]]
      rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ 0)]
      simp [limF, add_comm]
    rw [← hlim_sum]
    refine tendsto_tsum_of_dominated_convergence hbound (fun j => ?_) ?_
    · dsimp only [limF]
      split_ifs with hj0 hj1
      · subst hj0
        simp only [Int.cast_zero, mul_zero, zero_add, one_mul, sub_self, Real.exp_zero,
          Complex.ofReal_one, one_mul]
        have harg : Tendsto (fun n : ℕ =>
            Complex.I * ((κ n * Real.pi / (2 * Real.pi * β) : ℝ) : ℂ) * W) atTop
            (𝓝 (Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ))))) := by
          have hr : Tendsto (fun n : ℕ => κ n / (2 * β)) atTop (𝓝 (κStar / (2 * β))) :=
            hκ_lim.div_const _
          have hC := ((Complex.continuous_ofReal.tendsto _).comp hr).const_mul Complex.I |>.mul_const W
          have hv : Complex.I * ((κStar / (2 * β) : ℝ) : ℂ) * W =
              Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ))) := by push_cast; ring
          rw [hv] at hC
          refine hC.congr fun n => ?_
          dsimp only [Function.comp_def]
          have heq : κ n * Real.pi / (2 * Real.pi * β) = κ n / (2 * β) := by
            field_simp [Real.pi_ne_zero, hβ.ne']
          rw [heq]
        simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp harg
      · subst hj1
        have hzero_arg : ((2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2 = 0 := by
          push_cast; ring
        simp only [hzero_arg, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
        have harg : Tendsto (fun n : ℕ =>
            Complex.I * ((κ n * ((2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) : ℝ) : ℂ) * W) atTop
            (𝓝 (-Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ))))) := by
          have hr : Tendsto (fun n : ℕ => -(κ n / (2 * β))) atTop (𝓝 (-(κStar / (2 * β)))) :=
            (hκ_lim.div_const _).neg
          have hC := ((Complex.continuous_ofReal.tendsto _).comp hr).const_mul Complex.I |>.mul_const W
          have hv : Complex.I * ((-(κStar / (2 * β)) : ℝ) : ℂ) * W =
              -Complex.I * (((κStar : ℂ) * W) / (2 * (β : ℂ))) := by push_cast; ring
          rw [hv] at hC
          refine hC.congr fun n => ?_
          dsimp only [Function.comp_def]
          have heq : κ n * ((2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) = -(κ n / (2 * β)) := by
            push_cast; field_simp [Real.pi_ne_zero, hβ.ne']; ring
          rw [heq]
        simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp harg
      · have hjpos : (0 : ℝ) < δ * (j : ℝ) ^ 2 := by
          have hjne : (j : ℝ) ≠ 0 := by exact_mod_cast hj0
          positivity
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hzero : Tendsto (fun n : ℕ =>
            Real.exp (|W.im| * (2 * |(j : ℝ)| + 1) / (2 * β)) *
              Real.exp (-(C n * (δ * (j : ℝ) ^ 2)))) atTop (𝓝 0) := by
          have htoInf : Tendsto (fun n : ℕ => C n * (δ * (j : ℝ) ^ 2)) atTop atTop :=
            hC_atTop.atTop_mul_const hjpos
          simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp htoInf).const_mul _
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero
        filter_upwards [hκ_bd, hC_atTop.eventually_ge_atTop 0] with n hκn hCn
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
        have hre : (Complex.I * ((κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re ≤
            |W.im| * (2 * |(j : ℝ)| + 1) / (2 * β) := by
          have hsimp : κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) =
              κ n * (2 * (j : ℝ) + 1) / (2 * β) := by field_simp [Real.pi_ne_zero, hβ.ne']
          rw [hsimp, show Complex.I * ((κ n * (2 * (j : ℝ) + 1) / (2 * β) : ℝ) : ℂ) * W =
            (((κ n * (2 * (j : ℝ) + 1) / (2 * β) : ℝ) : ℂ)) * (Complex.I * W) by ring,
            Complex.re_ofReal_mul, Complex.I_mul_re]
          calc (κ n * (2 * (j : ℝ) + 1) / (2 * β)) * -W.im
              ≤ |(κ n * (2 * (j : ℝ) + 1) / (2 * β)) * -W.im| := le_abs_self _
            _ = |κ n| * |2 * (j : ℝ) + 1| / (2 * β) * |W.im| := by
                rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * β)]
            _ ≤ 1 * (2 * |(j : ℝ)| + 1) / (2 * β) * |W.im| := by
                gcongr
                calc |2 * (j : ℝ) + 1| ≤ |2 * (j : ℝ)| + |1| := abs_add_le _ _
                  _ = 2 * |(j : ℝ)| + 1 := by rw [abs_mul, abs_of_pos two_pos, abs_one]
            _ = |W.im| * (2 * |(j : ℝ)| + 1) / (2 * β) := by ring
        have hexp1 : Real.exp (-C n * (((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2)) ≤
            Real.exp (-(C n * (δ * (j : ℝ) ^ 2))) := by
          refine Real.exp_le_exp.mpr ?_
          have hg := hgap_off j hj0 hj1; dsimp only [δ]; nlinarith
        calc Real.exp (-C n * (((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2)) *
              Real.exp (Complex.I * ((κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re
            ≤ Real.exp (-(C n * (δ * (j : ℝ) ^ 2))) * Real.exp (|W.im| * (2 * |(j : ℝ)| + 1) / (2 * β)) :=
              mul_le_mul hexp1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = _ := mul_comm _ _
    · filter_upwards [hκ_bd, hC_atTop.eventually_ge_atTop C0] with n hκn hCn j
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp]
      have hre : (Complex.I * ((κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) : ℝ) : ℂ) * W).re ≤
          |W.im| / (2 * β) + (|W.im| / β) * |(j : ℝ)| := by
        have hsimp : κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) =
            κ n * (2 * (j : ℝ) + 1) / (2 * β) := by field_simp [Real.pi_ne_zero, hβ.ne']
        rw [hsimp, show Complex.I * ((κ n * (2 * (j : ℝ) + 1) / (2 * β) : ℝ) : ℂ) * W =
          (((κ n * (2 * (j : ℝ) + 1) / (2 * β) : ℝ) : ℂ)) * (Complex.I * W) by ring,
          Complex.re_ofReal_mul, Complex.I_mul_re]
        calc (κ n * (2 * (j : ℝ) + 1) / (2 * β)) * -W.im
            ≤ |(κ n * (2 * (j : ℝ) + 1) / (2 * β)) * -W.im| := le_abs_self _
          _ = |κ n| * |2 * (j : ℝ) + 1| / (2 * β) * |W.im| := by
              rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * β)]
          _ ≤ 1 * (2 * |(j : ℝ)| + 1) / (2 * β) * |W.im| := by
              gcongr
              calc |2 * (j : ℝ) + 1| ≤ |2 * (j : ℝ)| + |1| := abs_add_le _ _
                _ = 2 * |(j : ℝ)| + 1 := by rw [abs_mul, abs_of_pos two_pos, abs_one]
          _ = |W.im| / (2 * β) + (|W.im| / β) * |(j : ℝ)| := by field_simp [hβ.ne']; ring
      dsimp only [bound]
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hCn0 : 0 ≤ C n := le_trans hC0.le hCn
      by_cases hj0 : j = 0
      · subst hj0; simp only [Int.cast_zero, mul_zero, zero_add, one_mul, sub_self, abs_zero,
          zero_pow two_ne_zero, neg_zero, add_zero] at hre ⊢
        have : 0 ≤ 2 * |W.im| / β := by positivity
        linarith
      · by_cases hj1 : j = -1
        · subst hj1
          have hz : ((2 * ((-1 : ℤ) : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2 = 0 := by push_cast; ring
          rw [hz, mul_zero, zero_add]
          simp only [Int.cast_neg, Int.cast_one, abs_neg, abs_one, mul_one] at hre ⊢
          have hpos2 : 0 ≤ |W.im| / β := by positivity
          have h2eq : 2 * |W.im| / β = 2 * (|W.im| / β) := by ring
          have hsq1 : -((-1 : ℝ) ^ 2) = -1 := by norm_num
          linarith
        · have habs_le_sq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
            have hj1' : (1 : ℝ) ≤ |(j : ℝ)| := by
              have : (1 : ℤ) ≤ |j| := by rw [le_abs]; omega
              exact_mod_cast this
            nlinarith [sq_abs (j : ℝ), hj1']
          have hg := hgap_off j hj0 hj1
          have h1 : -C n * (((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2) ≤ -C0 * δ * (j : ℝ) ^ 2 := by
            have hmul : C0 * (δ * (j : ℝ) ^ 2) ≤ C n * (((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2) :=
              mul_le_mul hCn hg (by positivity) hCn0
            linarith
          have h2 : (|W.im| / β) * |(j : ℝ)| ≤ (|W.im| / β) * (j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left habs_le_sq (by positivity)
          have h3 : (|W.im| / β + 1) * (j : ℝ) ^ 2 ≤ (C0 * δ / 2) * (j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hC0_bd (sq_nonneg (j : ℝ))
          have h4 : 0 ≤ C0 * δ * (j : ℝ) ^ 2 := by positivity
          have hpos2 : 0 ≤ 2 * |W.im| / β := by positivity
          linarith
  have hden2 : (Complex.exp (Complex.I * (((κStar : ℂ) * 0) / (2 * (β : ℂ)))) +
      Complex.exp (-Complex.I * (((κStar : ℂ) * 0) / (2 * (β : ℂ))))) = 2 := by
    simp; norm_num
  have hdiv := (hnorm_sum S).div (hnorm_sum 0) (by rw [hden2]; norm_num)
  rw [hden2] at hdiv
  have hcos_eq : (Complex.exp (Complex.I * (((κStar : ℂ) * S) / (2 * (β : ℂ)))) +
      Complex.exp (-Complex.I * (((κStar : ℂ) * S) / (2 * (β : ℂ))))) / 2 =
      Complex.cos (((κStar : ℂ) * S) / (2 * (β : ℂ))) := by
    rw [Complex.cos]
    apply congrArg (· / 2)
    have h1 : Complex.I * (((κStar : ℂ) * S) / (2 * (β : ℂ))) = (((κStar : ℂ) * S) / (2 * (β : ℂ))) * Complex.I := by ring
    have h2 : -Complex.I * (((κStar : ℂ) * S) / (2 * (β : ℂ))) = -(((κStar : ℂ) * S) / (2 * (β : ℂ))) * Complex.I := by ring
    rw [h1, h2]
  rw [hcos_eq] at hdiv
  refine hdiv.congr fun n => ?_
  dsimp only [Pi.div_apply]
  have hexp_ne : (Real.exp (-C n * Real.pi ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hrew : ∀ W : ℂ,
      (∑' m : ℤ, (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ n * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W)) =
      (Real.exp (-C n * Real.pi ^ 2) : ℂ) *
        ∑' j : ℤ, (Real.exp (-C n * (((2 * (j : ℝ) + 1) * Real.pi) ^ 2 - Real.pi ^ 2)) : ℂ) *
          Complex.exp (Complex.I * ((κ n * ((2 * (j : ℝ) + 1) * Real.pi) / (2 * Real.pi * β) : ℝ) : ℂ) * W) := by
    intro W
    let G : ℤ → ℂ := fun m => (Real.exp (-C n * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((κ n * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * W)
    change (∑' m : ℤ, G m) = _
    rw [← shiftEquiv.tsum_eq G, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [G, shiftEquiv, Equiv.subRight_apply]
    rw [hshift_arg j, ← mul_assoc (Real.exp (-C n * Real.pi ^ 2) : ℂ), ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  have hrew0 := hrew 0
  simp only [mul_zero, Complex.exp_zero, mul_one] at hrew0
  rw [hrew S, hrew0, mul_div_mul_left _ _ hexp_ne]
  apply congrArg (_ / ·)
  refine tsum_congr fun j => by simp

/-- **Part (4) Model 1 — Branch-cut finite scaling (`σ(P2)² / P2 → α ∈ (0, ∞)`, `γ = (2 k + 1) π`):**
for `1 ≤ P1, 0 < β`, positive `σ : ℕ → ℝ` with `σ(P2)² / P2 → α > 0`, and `γ = (2 k + 1) π`,
`EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c)` converges to
`exp(cSqSum c / (2 β)) * cos(kappaEff α β * cSum c / (2 β))`
`= (1/2) * (windowOpenExp P1 β (kappaEff α β * π) (expObs c) + windowOpenExp P1 β (-(kappaEff α β * π)) (expObs c))`. -/
theorem part4_lattice_gauss_branch_cut_finite {P1 : ℕ} (hP1 : 1 ≤ P1) {β α : ℝ} (hβ : 0 < β) (hα : 0 < α)
    (k : ℤ) {σ : ℕ → ℝ} (hσ_pos : ∀ P2, 0 < σ P2)
    (hscale : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / (P2 : ℝ)) atTop (𝓝 α)) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β ((2 * (k : ℝ) + 1) * Real.pi) (gaussReg (σ P2)) (expObs c)) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        Complex.cos (((kappaEff α β : ℂ) * cSum c) / (2 * (β : ℂ))))) := by
  have hratio_M : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 α) := by
    have hMdiv : Tendsto (fun P2 : ℕ => (P2 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun P2 : ℕ => 1 - (P1 : ℝ) / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1)))
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      have hM : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
      push_cast; field_simp [hM]; ring
    have hmul := hscale.mul hMdiv
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hP2ne : (P2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P2).ne'
    have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    field_simp [hP2ne, hMne]
  have hκ_lim : Tendsto (fun P2 : ℕ => kappaFin (P1 + P2) β (σ P2)) atTop (𝓝 (kappaEff α β)) := by
    unfold kappaEff
    have hnum : Tendsto (fun P2 : ℕ => 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)))
        atTop (𝓝 (4 * Real.pi ^ 2 * β * α)) := hratio_M.const_mul _
    have hden : Tendsto (fun P2 : ℕ => 1 + 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)))
        atTop (𝓝 (1 + 4 * Real.pi ^ 2 * β * α)) := tendsto_const_nhds.add hnum
    have hdiv := hnum.div hden (by positivity)
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    dsimp only [Pi.div_apply]; unfold kappaFin
    have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    field_simp [hMne]
  have hC_atTop : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2)) atTop atTop := by
    have hCdiv : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ)) atTop
        (𝓝 (α / (2 * (1 + 4 * Real.pi ^ 2 * β * α)))) := by
      have hden : Tendsto (fun P2 : ℕ => 2 * (1 + 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ))))
          atTop (𝓝 (2 * (1 + 4 * Real.pi ^ 2 * β * α))) :=
        (tendsto_const_nhds.add (hratio_M.const_mul _)).const_mul 2
      have hdiv := hratio_M.div hden (by positivity)
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      dsimp only [Pi.div_apply]; unfold cGauss
      have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
      field_simp [hMne]
    have hpos : 0 < α / (2 * (1 + 4 * Real.pi ^ 2 * β * α)) := by positivity
    have hlt : α / (4 * (1 + 4 * Real.pi ^ 2 * β * α)) < α / (2 * (1 + 4 * Real.pi ^ 2 * β * α)) := by
      have hDne : 1 + 4 * Real.pi ^ 2 * β * α ≠ 0 := by positivity
      have heq : α / (4 * (1 + 4 * Real.pi ^ 2 * β * α)) =
          (1 / 2) * (α / (2 * (1 + 4 * Real.pi ^ 2 * β * α))) := by field_simp [hDne]; ring
      linarith
    have hev : ∀ᶠ P2 : ℕ in atTop,
        (α / (4 * (1 + 4 * Real.pi ^ 2 * β * α))) ≤ cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ) :=
      hCdiv.eventually (Ici_mem_nhds hlt)
    have hgrow : Tendsto (fun P2 : ℕ =>
        (α / (4 * (1 + 4 * Real.pi ^ 2 * β * α))) * ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [hev, eventually_ge_atTop 1] with P2 h1 hP2
    have hMpos : (0 : ℝ) < ((P1 + P2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P1 + P2)
    rwa [le_div_iff₀ hMpos] at h1
  have hκ_bd : ∀ᶠ P2 : ℕ in atTop, |kappaFin (P1 + P2) β (σ P2)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hb := kappaFin_bounds (by omega : 1 ≤ P1 + P2) hβ (hσ_pos P2)
    rw [abs_of_pos hb.1]; exact hb.2.le
  have hratio := part4_lattice_dual_ratio_branch_cut hβ k hC_atTop hκ_lim hκ_bd (cSum c)
  have hpref : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))))) := by
    have h0 : Tendsto (fun P2 : ℕ =>
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P2 : ℕ => ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ)) atTop
          (𝓝 ((1 - kappaEff α β : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto (1 - kappaEff α β)).comp (tendsto_const_nhds.sub hκ_lim)
      have h2 : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
        (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
      have hm := h1.mul h2
      rw [mul_zero] at hm
      refine hm.congr fun P2 => by ring
    have hs := (tendsto_const_nhds (x := cSqSum c / (2 * (β : ℂ)))).sub h0
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hs
  refine (hpref.mul hratio).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P2 hP2
  exact (EWindowReg_gauss_eq_dual hP1 hP2 hβ (hσ_pos P2) ((2 * (k : ℝ) + 1) * Real.pi) c).symm

/-- **Part (4) Model 1 — Branch-cut supercritical scaling (`σ(P2)² / P2 → +∞`, `γ = (2 k + 1) π`):**
for `1 ≤ P1`, `0 < β`, positive `σ : ℕ → ℝ` with `σ(P2)² / P2 → +∞`, and `k : ℤ`,
`EWindowReg P1 P2 β ((2 k + 1) π) (gaussReg (σ P2)) (expObs c)` converges to
`exp(cSqSum c / (2 β)) * cos(cSum c / (2 β))` (`κ = 1`). -/
theorem part4_lattice_gauss_branch_cut_infty {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β)
    (k : ℤ) {σ : ℕ → ℝ} (hσ_pos : ∀ P2, 0 < σ P2)
    (hscale : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / (P2 : ℝ)) atTop atTop) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β ((2 * (k : ℝ) + 1) * Real.pi) (gaussReg (σ P2)) (expObs c)) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))) *
        Complex.cos (cSum c / (2 * (β : ℂ))))) := by
  have hinv_ratio : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2) atTop (𝓝 0) := by
    have hP2_inv : Tendsto (fun P2 : ℕ => (P2 : ℝ) / (σ P2) ^ 2) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hscale).congr fun P2 => by simp [inv_div]
    have hMdiv : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) / (P2 : ℝ)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun P2 : ℕ => (P1 : ℝ) / (P2 : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
      rw [zero_add] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      have hP2ne : (P2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P2).ne'
      push_cast; field_simp [hP2ne]
    have hm := hMdiv.mul hP2_inv
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hP2ne : (P2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P2).ne'
    field_simp [hP2ne]
  have hκ_lim : Tendsto (fun P2 : ℕ => kappaFin (P1 + P2) β (σ P2)) atTop (𝓝 1) := by
    have hden : Tendsto (fun P2 : ℕ => ((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β)
        atTop (𝓝 (0 + 4 * Real.pi ^ 2 * β)) := hinv_ratio.add tendsto_const_nhds
    rw [zero_add] at hden
    have hdiv := (tendsto_const_nhds (x := 4 * Real.pi ^ 2 * β)).div hden (by positivity)
    rw [div_self (by positivity)] at hdiv
    refine hdiv.congr fun P2 => ?_
    dsimp only [Pi.div_apply]; unfold kappaFin
    have hσne : (σ P2) ^ 2 ≠ 0 := pow_ne_zero 2 (hσ_pos P2).ne'
    have hden_eq : ((P1 + P2 : ℕ) : ℝ) + 4 * Real.pi ^ 2 * β * (σ P2) ^ 2 =
        (σ P2) ^ 2 * (((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β) := by
      rw [mul_add, mul_div_cancel₀ _ hσne]; ring
    rw [hden_eq]; field_simp [(hσ_pos P2).ne']
  have hC_atTop : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2)) atTop atTop := by
    have hCdiv : Tendsto (fun P2 : ℕ => cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ)) atTop
        (𝓝 (1 / (8 * Real.pi ^ 2 * β))) := by
      have hden : Tendsto (fun P2 : ℕ => 2 * (((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β))
          atTop (𝓝 (2 * (0 + 4 * Real.pi ^ 2 * β))) :=
        (hinv_ratio.add tendsto_const_nhds).const_mul 2
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by positivity)
      have hv : 1 / (2 * (0 + 4 * Real.pi ^ 2 * β)) = 1 / (8 * Real.pi ^ 2 * β) := by ring
      rw [hv] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with P2 hP2
      dsimp only [Pi.div_apply]; unfold cGauss
      have hσne : (σ P2) ^ 2 ≠ 0 := pow_ne_zero 2 (hσ_pos P2).ne'
      have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
      have hden_eq : ((P1 + P2 : ℕ) : ℝ) + 4 * Real.pi ^ 2 * β * (σ P2) ^ 2 =
          (σ P2) ^ 2 * (((P1 + P2 : ℕ) : ℝ) / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β) := by
        rw [mul_add, mul_div_cancel₀ _ hσne]; ring
      rw [hden_eq]
      field_simp [(hσ_pos P2).ne', hMne]
    have hev : ∀ᶠ P2 : ℕ in atTop,
        (1 / (16 * Real.pi ^ 2 * β)) ≤ cGauss (P1 + P2) β (σ P2) / ((P1 + P2 : ℕ) : ℝ) :=
      hCdiv.eventually (Ici_mem_nhds (by
        have hpos : 0 < 8 * Real.pi ^ 2 * β := by positivity
        exact one_div_lt_one_div_of_lt hpos (by linarith)))
    have hgrow : Tendsto (fun P2 : ℕ =>
        (1 / (16 * Real.pi ^ 2 * β)) * ((P1 + P2 : ℕ) : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
    refine tendsto_atTop_mono' atTop ?_ hgrow
    filter_upwards [hev, eventually_ge_atTop 1] with P2 h1 hP2
    have hMpos : (0 : ℝ) < ((P1 + P2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P1 + P2)
    rwa [le_div_iff₀ hMpos] at h1
  have hκ_bd : ∀ᶠ P2 : ℕ in atTop, |kappaFin (P1 + P2) β (σ P2)| ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    have hb := kappaFin_bounds (by omega : 1 ≤ P1 + P2) hβ (hσ_pos P2)
    rw [abs_of_pos hb.1]; exact hb.2.le
  have hratio := part4_lattice_dual_ratio_branch_cut hβ k hC_atTop hκ_lim hκ_bd (cSum c)
  simp only [Complex.ofReal_one, one_mul] at hratio
  have hpref : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (Complex.exp (cSqSum c / (2 * (β : ℂ))))) := by
    have h0 : Tendsto (fun P2 : ℕ =>
        ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
          (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P2 : ℕ => ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ)) atTop (𝓝 0) := by
        rw [← Complex.ofReal_zero]
        exact (Complex.continuous_ofReal.tendsto 0).comp
          (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hκ_lim)
      have h2 : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
        (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
      have hm := h1.mul h2
      rw [mul_zero] at hm
      refine hm.congr fun P2 => by ring
    have hs := (tendsto_const_nhds (x := cSqSum c / (2 * (β : ℂ)))).sub h0
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hs
  refine (hpref.mul hratio).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with P2 hP2
  exact (EWindowReg_gauss_eq_dual hP1 hP2 hβ (hσ_pos P2) ((2 * (k : ℝ) + 1) * Real.pi) c).symm

/-- **Uniform positive lower bound on `regGen (gaussReg s) γ` for ALL `0 < s ≤ 1` and ALL `γ : ℝ`:**
there exists a universal constant `c0 > 0` such that `c0 ≤ (regGen (gaussReg s) γ).re` whenever
`0 < s ≤ 1`. -/
lemma regGen_gaussReg_uniform_pos_le_one :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ γ : ℝ,
      c0 ≤ (regGen (gaussReg s) γ).re := by
  let c0 : ℝ := min (1 / 2) (Real.sqrt (2 * Real.pi) * (1 / 2) * Real.exp (-(Real.pi ^ 2 / 2)))
  refine ⟨c0, lt_min (by norm_num) (by positivity), fun {s} hs0 hs1 γ => ?_⟩
  by_cases hhalf : 1 / 2 ≤ s
  · -- For `1/2 ≤ s ≤ 1`: use `regGen_gaussReg_pos`
    have hlb := (regGen_gaussReg_pos hs0 γ).2.1
    have hmono : Real.sqrt (2 * Real.pi) * (1 / 2) * Real.exp (-(Real.pi ^ 2 / 2)) ≤
        Real.sqrt (2 * Real.pi) * s * Real.exp (-(Real.pi ^ 2 * s ^ 2 / 2)) := by
      have hsq : s ^ 2 ≤ 1 := by nlinarith
      have hexp : Real.exp (-(Real.pi ^ 2 / 2)) ≤ Real.exp (-(Real.pi ^ 2 * s ^ 2 / 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg Real.pi])
      have hmul := mul_le_mul hhalf hexp (Real.exp_pos _).le hs0.le
      have hsq2 : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
      nlinarith
    exact (min_le_right _ _).trans (hmono.trans hlb)
  · -- For `0 < s < 1/2`: primal sum has `r(0) = 1` and `∑_{q ≠ 0} exp(-q^2/(2 s^2)) ≤ 2 ∑_{n ≥ 1} e^{-2 n} < 1/2`
    push Not at hhalf
    have hsumC : Summable (fun q : ℤ => (gaussReg s q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ))) := by
      refine Summable.of_norm_bounded (gaussReg_summable hs0) fun q => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussReg_nonneg s q),
        show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_mul_real, mul_one]
    have hre : (regGen (gaussReg s) γ).re = ∑' q : ℤ, gaussReg s q * Real.cos (γ * (q : ℝ)) := by
      unfold regGen; rw [Complex.re_tsum hsumC]
      refine tsum_congr fun q => ?_
      rw [Complex.re_ofReal_mul, show Complex.I * (γ : ℂ) * (q : ℂ) = ((γ * (q : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, Complex.add_re, ← Complex.ofReal_cos, Complex.ofReal_re,
        ← Complex.ofReal_sin, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    have hre_sum : Summable (fun q : ℤ => gaussReg s q * Real.cos (γ * (q : ℝ))) :=
      Summable.of_norm_bounded (gaussReg_summable hs0) fun q => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussReg_nonneg s q)]
        simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (gaussReg_nonneg s q)
    have h1_pos : Summable (fun n : ℕ => gaussReg s ((n + 1 : ℕ) : ℤ) * Real.cos (γ * (((n + 1 : ℕ) : ℤ) : ℝ))) :=
      hre_sum.comp_injective (fun a b h => by omega)
    have h2_neg : Summable (fun n : ℕ => gaussReg s (-((n + 1 : ℕ) : ℤ)) * Real.cos (γ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ))) :=
      hre_sum.comp_injective (fun a b h => by omega)
    rw [hre, tsum_int_split_real hre_sum]
    have h0_val : gaussReg s 0 * Real.cos (γ * ((0 : ℤ) : ℝ)) = 1 := by simp [gaussReg]
    rw [h0_val]
    -- Bound each tail `n ≥ 0` term by `exp(-2 * (n + 1))`
    have he2 : Real.exp (-2 : ℝ) < 1 / 5 := by
      have he_lb : (5 : ℝ) / 2 ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have he2_lb : (25 : ℝ) / 4 ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_natCast_mul]
        nlinarith [he_lb]
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 2)]
      linarith
    have hgeom_sum : Summable (fun n : ℕ => Real.exp (-2) * (Real.exp (-2)) ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (by linarith)).mul_left _
    have hgeom_val : (∑' n : ℕ, Real.exp (-2) * (Real.exp (-2)) ^ n) ≤ 1 / 4 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
      have h1e : 0 < 1 - Real.exp (-2) := by linarith
      rw [← div_eq_mul_inv, div_le_iff₀ h1e]; linarith
    have hterm_bd : ∀ n : ℕ, gaussReg s ((n + 1 : ℕ) : ℤ) ≤ Real.exp (-2) * (Real.exp (-2)) ^ n := by
      intro n
      unfold gaussReg
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hs2 : 2 * s ^ 2 ≤ 1 / 2 := by nlinarith
      have hge1 : (n + 1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
      have hdiv : 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 / (2 * s ^ 2) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
      push_cast at hge1 hdiv ⊢
      rw [neg_div]; linarith
    have hpos_ge : -(1 / 4 : ℝ) ≤ ∑' n : ℕ, gaussReg s ((n + 1 : ℕ) : ℤ) * Real.cos (γ * (((n + 1 : ℕ) : ℤ) : ℝ)) := by
      have hle : (∑' n : ℕ, -(Real.exp (-2) * (Real.exp (-2)) ^ n)) ≤
          ∑' n : ℕ, gaussReg s ((n + 1 : ℕ) : ℤ) * Real.cos (γ * (((n + 1 : ℕ) : ℤ) : ℝ)) := by
        refine hgeom_sum.neg.tsum_le_tsum (fun n => ?_) h1_pos
        have hcos : -1 ≤ Real.cos (γ * (((n + 1 : ℕ) : ℤ) : ℝ)) := Real.neg_one_le_cos _
        have h1' := mul_le_mul_of_nonneg_left hcos (gaussReg_nonneg s ((n + 1 : ℕ) : ℤ))
        have h2' := hterm_bd n
        linarith
      rw [tsum_neg] at hle; linarith
    have hneg_ge : -(1 / 4 : ℝ) ≤
        ∑' n : ℕ, gaussReg s (-((n + 1 : ℕ) : ℤ)) * Real.cos (γ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
      have hle : (∑' n : ℕ, -(Real.exp (-2) * (Real.exp (-2)) ^ n)) ≤
          ∑' n : ℕ, gaussReg s (-((n + 1 : ℕ) : ℤ)) * Real.cos (γ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
        refine hgeom_sum.neg.tsum_le_tsum (fun n => ?_) h2_neg
        have hcos : -1 ≤ Real.cos (γ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := Real.neg_one_le_cos _
        have h1' := mul_le_mul_of_nonneg_left hcos (gaussReg_nonneg s (-((n + 1 : ℕ) : ℤ)))
        have heven : gaussReg s (-((n + 1 : ℕ) : ℤ)) = gaussReg s ((n + 1 : ℕ) : ℤ) := by
          unfold gaussReg; congr 1; push_cast; ring
        rw [heven] at h1' ⊢
        linarith [hterm_bd n]
      rw [tsum_neg] at hle; linarith
    have h12 : (1 / 2 : ℝ) ≤ 1 + (∑' n : ℕ, gaussReg s ((n + 1 : ℕ) : ℤ) * Real.cos (γ * (((n + 1 : ℕ) : ℤ) : ℝ))) +
        ∑' n : ℕ, gaussReg s (-((n + 1 : ℕ) : ℤ)) * Real.cos (γ * ((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ)) := by
      linarith [hpos_ge, hneg_ge]
    exact (min_le_left _ _).trans h12

/-- Bound on the dual-sum ratio in terms of `C` and `κ`.
The large-width branch of `part4_lattice_gauss_zero_alpha` uses this bound. -/
lemma part4_lattice_gauss_large_sigma_ratio_bound {β γ C κ : ℝ} (hβ : 0 < β) (S : ℂ)
    (hκ_pos : 0 < κ)
    (hC_ge : 1 / (2 * (1 + 4 * Real.pi ^ 2 * β)) ≤ C)
    (hκ_le_half : κ ≤ 1 / 2)
    (hκ_le_tail : κ ≤ Real.pi ^ 2 * (1 / (2 * (1 + 4 * Real.pi ^ 2 * β))) * β / (‖S‖ + 1)) :
    let C_low : ℝ := 1 / (2 * (1 + 4 * Real.pi ^ 2 * β))
    let B2 : ℝ := 3 * (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) +
        (‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
          ∑' j : ℤ, (Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)
    ‖((∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) /
       (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ))) - 1‖ ≤ B2 * κ := by
  intro C_low B2
  have hC_low : 0 < C_low := by dsimp only [C_low]; positivity
  obtain ⟨k0, hk0⟩ := wrap_sub_eq_int_mul γ
  have htail_sum : Summable (fun j : ℤ =>
      (Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) := by
    have hs0 : Summable (fun j : ℤ => Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq (by positivity)
    have hs1 : Summable (fun j : ℤ => |(j : ℝ)| * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) := by
      have hs_half := summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 * C_low / 2)
      refine (hs_half.mul_left (2 / (Real.pi ^ 2 * C_low))).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      have hsplit : Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) =
          Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) *
            Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have habs_sq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by
        by_cases hj : j = 0
        · subst hj; simp
        · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
            have : (1 : ℤ) ≤ |j| := by rw [le_abs]; omega
            exact_mod_cast this
          nlinarith [sq_abs (j : ℝ), hj1]
      have hu : Real.pi ^ 2 * C_low / 2 * |(j : ℝ)| ≤ Real.exp (Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2) := by
        have h1 : Real.pi ^ 2 * C_low / 2 * |(j : ℝ)| ≤ Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left habs_sq (by positivity)
        linarith [Real.add_one_le_exp (Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2)]
      have hmul : Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * (Real.pi ^ 2 * C_low / 2 * |(j : ℝ)|) ≤ 1 := by
        calc Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * (Real.pi ^ 2 * C_low / 2 * |(j : ℝ)|)
            ≤ Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) *
                Real.exp (Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
          _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
          _ = 1 := Real.exp_zero
      have hpos_c : 0 < Real.pi ^ 2 * C_low := by positivity
      calc |(j : ℝ)| * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)
          = (2 / (Real.pi ^ 2 * C_low)) * Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) *
              (Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * (Real.pi ^ 2 * C_low / 2 * |(j : ℝ)|)) := by
              rw [hsplit]; field_simp [hpos_c.ne']
        _ ≤ (2 / (Real.pi ^ 2 * C_low)) * Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := mul_one _
    refine ((hs0.mul_left Real.pi).add (hs1.mul_left (2 * Real.pi))).congr fun j => by ring
  have hB2_nn : 0 ≤ B2 := by
    dsimp only [B2]
    refine add_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun j => by positivity))
  let shiftEquiv : ℤ ≃ ℤ := Equiv.subRight k0
  have hshift_arg : ∀ j : ℤ, γ + 2 * Real.pi * ((j - k0 : ℤ) : ℝ) = wrap γ + 2 * Real.pi * (j : ℝ) := fun j => by
    push_cast; linarith
  let Num := ∑' j : ℤ, (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
      Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)
  let Den := ∑' j : ℤ, (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ)
  have hrat_eq : (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
        Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) /
      (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ)) = Num / Den := by
    have hexp_ne : (Real.exp (-C * (wrap γ) ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    have hrew_num : (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) =
        (Real.exp (-C * (wrap γ) ^ 2) : ℂ) * Num := by
      let G : ℤ → ℂ := fun m => (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
          Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)
      change (∑' m : ℤ, G m) = _
      rw [← shiftEquiv.tsum_eq G, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [G, shiftEquiv, Equiv.subRight_apply]
      rw [hshift_arg j, ← mul_assoc (Real.exp (-C * (wrap γ) ^ 2) : ℂ), ← Complex.ofReal_mul, ← Real.exp_add]
      congr 2; ring
    have hrew_den : (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ)) =
        (Real.exp (-C * (wrap γ) ^ 2) : ℂ) * Den := by
      let G : ℤ → ℂ := fun m => (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ)
      change (∑' m : ℤ, G m) = _
      rw [← shiftEquiv.tsum_eq G, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      simp only [G, shiftEquiv, Equiv.subRight_apply]
      rw [hshift_arg j, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [hrew_num, hrew_den, mul_div_mul_left _ _ hexp_ne]
  rw [hrat_eq]
  have hgap2 : ∀ j : ℤ, 2 ≤ |j| →
      2 * Real.pi ^ 2 * (j : ℝ) ^ 2 ≤ (wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2 := by
    intro j hj
    have hjR : (2 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj
    have hw : |wrap γ| ≤ Real.pi := abs_le.mpr ⟨(wrap_gt_neg_pi γ).le, wrap_le_pi γ⟩
    have hlin : -(Real.pi * |(j : ℝ)|) ≤ wrap γ * (j : ℝ) := by
      have h1 : -(Real.pi * |(j : ℝ)|) ≤ -(|wrap γ| * |(j : ℝ)|) := by nlinarith [abs_nonneg (j : ℝ)]
      have h2 : -(|wrap γ| * |(j : ℝ)|) ≤ wrap γ * (j : ℝ) := by rw [← abs_mul]; exact neg_abs_le _
      linarith
    have hsq : 2 * |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by nlinarith [sq_abs (j : ℝ), hjR]
    have h1 : -(4 * Real.pi ^ 2 * |(j : ℝ)|) ≤ 4 * Real.pi * (wrap γ * (j : ℝ)) := by nlinarith [Real.pi_pos, hlin]
    have h2 : 4 * Real.pi ^ 2 * |(j : ℝ)| ≤ 2 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * Real.pi ^ 2); linarith
    have hexp : (wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2 =
        4 * Real.pi * (wrap γ * (j : ℝ)) + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by ring
    linarith
  have hgap0 : ∀ j : ℤ, 0 ≤ (wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp
    · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
        have : (1 : ℤ) ≤ |j| := by rw [le_abs]; omega
        exact_mod_cast this
      have hw : |wrap γ| ≤ Real.pi := abs_le.mpr ⟨(wrap_gt_neg_pi γ).le, wrap_le_pi γ⟩
      have hlin : -(Real.pi * |(j : ℝ)|) ≤ wrap γ * (j : ℝ) := by
        have h1 : -(Real.pi * |(j : ℝ)|) ≤ -(|wrap γ| * |(j : ℝ)|) := by nlinarith [abs_nonneg (j : ℝ)]
        have h2 : -(|wrap γ| * |(j : ℝ)|) ≤ wrap γ * (j : ℝ) := by rw [← abs_mul]; exact neg_abs_le _
        linarith
      have hsq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by nlinarith [sq_abs (j : ℝ), hj1]
      have h1 : -(4 * Real.pi ^ 2 * |(j : ℝ)|) ≤ 4 * Real.pi * (wrap γ * (j : ℝ)) := by nlinarith [Real.pi_pos, hlin]
      have h2 : 4 * Real.pi ^ 2 * |(j : ℝ)| ≤ 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      have hexp : (wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2 =
          4 * Real.pi * (wrap γ * (j : ℝ)) + 4 * Real.pi ^ 2 * (j : ℝ) ^ 2 := by ring
      linarith
  have hden_sumR : Summable (fun j : ℤ => Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2))) := by
    have hdom : Summable (fun j : ℤ => if |j| < 2 then (1 : ℝ) else Real.exp (-(2 * Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) := by
      have hs := summable_exp_neg_mul_int_sq (by positivity : 0 < 2 * Real.pi ^ 2 * C_low)
      have hfin : Summable (fun j : ℤ => if |j| < 2 then 1 - Real.exp (-(2 * Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) else 0) :=
        summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun j hj => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have : ¬ |j| < 2 := by rw [abs_lt]; omega
          simp [this]
      exact (hfin.add hs).congr fun j => by split_ifs <;> ring
    refine hdom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun j => ?_
    split_ifs with hj
    · exact Real.exp_le_one_iff.mpr (by nlinarith [hgap0 j, hC_low, hC_ge])
    · push Not at hj
      refine Real.exp_le_exp.mpr ?_
      have hmul : C_low * (2 * Real.pi ^ 2 * (j : ℝ) ^ 2) ≤ C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2) :=
        mul_le_mul hC_ge (hgap2 j hj) (by positivity) (hC_low.le.trans hC_ge)
      linarith
  have hDen_ge1 : 1 ≤ ‖Den‖ := by
    have hDenR : Den = ((∑' j : ℤ, Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℝ) : ℂ) := by
      dsimp only [Den]; rw [Complex.ofReal_tsum]
    rw [hDenR, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)]
    have h0 := hden_sumR.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
    simpa using h0
  have hDen_ne : Den ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hDen_ge1)
  have hterm_diff : ∀ j : ℤ,
      ‖(Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
          (Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S) - 1)‖ ≤
      (if |j| < 2 then (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) * κ
       else ((‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
         ((Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2))) * κ) := by
    intro j
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    let z := Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S
    have hftc := norm_exp_sub_one_le_mul_exp_max z
    have hw : |wrap γ| ≤ Real.pi := abs_le.mpr ⟨(wrap_gt_neg_pi γ).le, wrap_le_pi γ⟩
    have harg_le : |wrap γ + 2 * Real.pi * (j : ℝ)| ≤ Real.pi + 2 * Real.pi * |(j : ℝ)| := by
      calc |wrap γ + 2 * Real.pi * (j : ℝ)| ≤ |wrap γ| + |2 * Real.pi * (j : ℝ)| := abs_add_le _ _
        _ = |wrap γ| + 2 * Real.pi * |(j : ℝ)| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        _ ≤ Real.pi + 2 * Real.pi * |(j : ℝ)| := by linarith
    have hz_norm : ‖z‖ ≤ κ * (Real.pi + 2 * Real.pi * |(j : ℝ)|) * ‖S‖ / (2 * Real.pi * β) := by
      dsimp only [z]
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_pos hκ_pos, abs_of_pos (by positivity : 0 < 2 * Real.pi * β)]
      have h1 : κ * |wrap γ + 2 * Real.pi * (j : ℝ)| / (2 * Real.pi * β) * ‖S‖ =
          κ * |wrap γ + 2 * Real.pi * (j : ℝ)| * ‖S‖ / (2 * Real.pi * β) := by ring
      rw [h1]; gcongr
    have hz_re : max z.re 0 ≤ κ * (Real.pi + 2 * Real.pi * |(j : ℝ)|) * ‖S‖ / (2 * Real.pi * β) :=
      max_le ((Complex.re_le_norm z).trans hz_norm) (by positivity)
    split_ifs with hj
    · have hj1 : |(j : ℝ)| ≤ 1 := by
        have : |j| ≤ 1 := by omega
        exact_mod_cast this
      have hexp1 : Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hgap0 j, hC_low, hC_ge])
      have hz3 : ‖z‖ ≤ 3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * κ := by
        calc ‖z‖ ≤ κ * (Real.pi + 2 * Real.pi * |(j : ℝ)|) * ‖S‖ / (2 * Real.pi * β) := hz_norm
          _ ≤ κ * (Real.pi + 2 * Real.pi * 1) * ‖S‖ / (2 * Real.pi * β) := by gcongr
          _ = 3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * κ := by ring
      have hre3 : max z.re 0 ≤ 3 * Real.pi * ‖S‖ / (2 * Real.pi * β) := by
        calc max z.re 0 ≤ 3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * κ :=
              max_le ((Complex.re_le_norm z).trans hz3) (by positivity)
          _ ≤ 3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * 1 :=
              mul_le_mul_of_nonneg_left (by linarith [hκ_le_half]) (by positivity)
          _ = 3 * Real.pi * ‖S‖ / (2 * Real.pi * β) := mul_one _
      calc Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) * ‖Complex.exp z - 1‖
          ≤ 1 * (‖z‖ * Real.exp (max z.re 0)) :=
            mul_le_mul hexp1 hftc (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * κ) *
              Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) := by
            rw [one_mul, one_mul]
            exact mul_le_mul hz3 (Real.exp_le_exp.mpr hre3) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    · push Not at hj
      have hj2 : (2 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast hj
      have hsq : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by nlinarith [sq_abs (j : ℝ), hj2]
      have hκS : κ * ‖S‖ / β ≤ Real.pi ^ 2 * C_low := by
        have h1 : κ * (‖S‖ + 1) ≤ Real.pi ^ 2 * C_low * β := (le_div_iff₀ (by positivity)).mp hκ_le_tail
        rw [div_le_iff₀ hβ]; nlinarith [hκ_pos]
      have hre_tail : max z.re 0 ≤ Real.pi * ‖S‖ / (2 * Real.pi * β) + (Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2 := by
        calc max z.re 0 ≤ κ * (Real.pi + 2 * Real.pi * |(j : ℝ)|) * ‖S‖ / (2 * Real.pi * β) := hz_re
          _ = κ * (Real.pi * ‖S‖ / (2 * Real.pi * β)) + (κ * ‖S‖ / β) * |(j : ℝ)| := by
              field_simp [Real.pi_ne_zero, hβ.ne']
          _ ≤ 1 * (Real.pi * ‖S‖ / (2 * Real.pi * β)) + (Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2 := by
              have h1 : κ * (Real.pi * ‖S‖ / (2 * Real.pi * β)) ≤ 1 * (Real.pi * ‖S‖ / (2 * Real.pi * β)) :=
                mul_le_mul_of_nonneg_right (by linarith [hκ_le_half]) (by positivity)
              have h2 : (κ * ‖S‖ / β) * |(j : ℝ)| ≤ (Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2 :=
                mul_le_mul hκS hsq (abs_nonneg _) (by positivity)
              linarith
          _ = _ := by ring
      have hexp_gap : Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) ≤
          Real.exp (-(2 * Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul : C_low * (2 * Real.pi ^ 2 * (j : ℝ) ^ 2) ≤ C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2) :=
          mul_le_mul hC_ge (hgap2 j hj) (by positivity) (hC_low.le.trans hC_ge)
        linarith
      have hexp_comb : Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) *
          Real.exp (max z.re 0) ≤
          Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) := by
        calc Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) * Real.exp (max z.re 0)
            ≤ Real.exp (-(2 * Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) *
                Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β) + (Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) :=
              mul_le_mul hexp_gap (Real.exp_le_exp.mpr hre_tail) (Real.exp_pos _).le (Real.exp_pos _).le
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) * ‖Complex.exp z - 1‖
          ≤ Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) * (‖z‖ * Real.exp (max z.re 0)) :=
            mul_le_mul_of_nonneg_left hftc (Real.exp_pos _).le
        _ = ‖z‖ * (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) * Real.exp (max z.re 0)) := by ring
        _ ≤ (κ * (Real.pi + 2 * Real.pi * |(j : ℝ)|) * ‖S‖ / (2 * Real.pi * β)) *
              (Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) :=
            mul_le_mul hz_norm hexp_comb (by positivity) (by positivity)
        _ = _ := by ring
  let domF : ℤ → ℝ := fun j =>
    (if |j| < 2 then (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) * κ else 0) +
    (((‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
      ((Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2))) * κ)
  have hdomF_fin : Summable (fun j : ℤ =>
      if |j| < 2 then (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) * κ else 0) :=
    summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun j hj => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have : ¬ |j| < 2 := by rw [abs_lt]; omega
      simp [this]
  have hdomF_tail : Summable (fun j : ℤ =>
      ((‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
        ((Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2))) * κ) :=
    ((htail_sum.mul_left ((‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)))).mul_right κ).congr
      fun j => by ring
  have hdomF_sum : Summable domF := hdomF_fin.add hdomF_tail
  have hterm_le_dom : ∀ j : ℤ,
      ‖(Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
          (Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S) - 1)‖ ≤
      domF j := fun j => (hterm_diff j).trans (by
    dsimp only [domF]; split_ifs
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left le_rfl)
  have hdiff_sum : Summable (fun j : ℤ =>
      (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
        (Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S) - 1)) :=
    Summable.of_norm_bounded hdomF_sum hterm_le_dom
  have hDen_sumC : Summable (fun j : ℤ =>
      (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ)) :=
    Complex.summable_ofReal.mpr hden_sumR
  have hNum_sub_Den : Num - Den =
      ∑' j : ℤ, (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
        (Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S) - 1) := by
    have hNum_eq : Num = (∑' j : ℤ, (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
          (Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S) - 1)) + Den := by
      rw [← hdiff_sum.tsum_add hDen_sumC]
      dsimp only [Num]; refine tsum_congr fun j => by ring
    rw [hNum_eq, add_sub_cancel_right]
  have hdomF_val : (∑' j : ℤ, domF j) = B2 * κ := by
    dsimp only [domF]
    rw [hdomF_fin.tsum_add hdomF_tail]
    have h3val : (∑' j : ℤ, if |j| < 2 then
          (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) * κ else 0) =
        3 * (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) * κ := by
      rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) fun j hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have : ¬ |j| < 2 := by rw [abs_lt]; omega
        simp [this]]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num; ring
    have htail_val : (∑' j : ℤ,
          ((‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
            ((Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2))) * κ) =
        ((‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
          ∑' j : ℤ, (Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) * κ := by
      rw [tsum_mul_right, tsum_mul_left]
    rw [h3val, htail_val]; dsimp only [B2]; ring
  rw [div_sub_one hDen_ne, norm_div, hNum_sub_Den]
  have hnum_bd : ‖∑' j : ℤ, (Real.exp (-C * ((wrap γ + 2 * Real.pi * (j : ℝ)) ^ 2 - (wrap γ) ^ 2)) : ℂ) *
        (Complex.exp (Complex.I * ((κ * (wrap γ + 2 * Real.pi * (j : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S) - 1)‖ ≤
      B2 * κ := by
    rw [← hdomF_val]
    exact (norm_tsum_le_tsum_norm hdiff_sum.norm).trans (hdiff_sum.norm.tsum_le_tsum hterm_le_dom hdomF_sum)
  calc _ ≤ (B2 * κ) / 1 := div_le_div₀ (mul_nonneg hB2_nn hκ_pos.le) hnum_bd zero_lt_one hDen_ge1
    _ = B2 * κ := div_one _

/-- **Part (4) Model 1 — Subcritical scaling (`σ(P2)² / P2 → 0`) at EVERY `γ : ℝ` (including `γ = π`):**
for `1 ≤ P1, 0 < β`, ANY positive sequence `σ : ℕ → ℝ` with `σ(P2)² / P2 → 0` (whether `σ → 0`,
bounded, oscillating, or `σ → ∞` slowly), and ANY `γ : ℝ`,
`EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c) → windowOpenExp P1 β 0 (expObs c)`. -/
theorem part4_lattice_gauss_zero_alpha {P1 : ℕ} (hP1 : 1 ≤ P1) {β : ℝ} (hβ : 0 < β) (γ : ℝ)
    {σ : ℕ → ℝ} (hσ_pos : ∀ P2, 0 < σ P2)
    (hscale : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / (P2 : ℝ)) atTop (𝓝 0)) (c : Fin P1 → ℂ) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c)) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
  have hratio_M : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hscale
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by exact_mod_cast (by omega : 0 < P2)) ?_
    exact_mod_cast (by omega : P2 ≤ P1 + P2)
  have hκ_lim : Tendsto (fun P2 : ℕ => kappaFin (P1 + P2) β (σ P2)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun P2 : ℕ => 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)))
        atTop (𝓝 0) := by simpa using hratio_M.const_mul (4 * Real.pi ^ 2 * β)
    have hden : Tendsto (fun P2 : ℕ => 1 + 4 * Real.pi ^ 2 * β * ((σ P2) ^ 2 / ((P1 + P2 : ℕ) : ℝ)))
        atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hnum
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with P2 hP2
    dsimp only [Pi.div_apply]; unfold kappaFin
    have hMne : ((P1 + P2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < P1 + P2).ne'
    field_simp [hMne]
  -- Show the ratio `EWindowReg / pref_0 → 1` by splitting at each `P2` into `σ P2 ≤ 1` (primal) vs `1 < σ P2` (dual)
  obtain ⟨c0, hc0_pos, hc0_lb⟩ := regGen_gaussReg_uniform_pos_le_one
  let S : ℂ := cSum c
  -- Primal bound for `σ ≤ 1`: `‖(num - den) / den‖ ≤ B1 / M`
  let B1 : ℝ := (2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) *
      ∑' q : ℤ, gaussReg 1 q * |(q : ℝ)|) / c0
  have hgauss1_m1 : Summable (fun q : ℤ => gaussReg 1 q * |(q : ℝ)|) := by
    refine ((gaussReg_summable zero_lt_one).add (gaussReg_summable_sq zero_lt_one)).of_nonneg_of_le
      (fun q => mul_nonneg (gaussReg_nonneg 1 q) (abs_nonneg _)) fun q => ?_
    have habs : |(q : ℝ)| ≤ 1 + (q : ℝ) ^ 2 := by nlinarith [sq_nonneg (|(q : ℝ)| - 1), sq_abs (q : ℝ)]
    linarith [mul_le_mul_of_nonneg_left habs (gaussReg_nonneg 1 q)]
  -- Dual bound for `1 < σ`: `C ≥ C_low := 1 / (2 (1 + 4 π² β)) > 0`, so `‖ratio - 1‖ ≤ B2 * κ` once `κ` is small!
  let C_low : ℝ := 1 / (2 * (1 + 4 * Real.pi ^ 2 * β))
  have hC_low : 0 < C_low := by dsimp only [C_low]; positivity
  obtain ⟨k0, hk0⟩ := wrap_sub_eq_int_mul γ
  let κ_small : ℝ := min (1 / 2) (Real.pi ^ 2 * C_low * β / (‖S‖ + 1))
  have hκ_small : 0 < κ_small := lt_min (by norm_num) (by positivity)
  have htail_sum : Summable (fun j : ℤ =>
      (Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) := by
    have hs0 : Summable (fun j : ℤ => Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) :=
      summable_exp_neg_mul_int_sq (by positivity)
    have hs1 : Summable (fun j : ℤ => |(j : ℝ)| * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)) := by
      have hs_half := summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 * C_low / 2)
      refine (hs_half.mul_left (2 / (Real.pi ^ 2 * C_low))).of_nonneg_of_le
        (fun j => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) fun j => ?_
      have hu : Real.pi ^ 2 * C_low / 2 * |(j : ℝ)| ≤ Real.exp (Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2) := by
        have habs : |(j : ℝ)| ≤ 1 + (j : ℝ) ^ 2 := by nlinarith [sq_nonneg (|(j : ℝ)| - 1), sq_abs (j : ℝ)]
        have h0 := Real.add_one_le_exp (Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2)
        -- Actually use `|j| ≤ j^2` for `j ≠ 0` and `0 ≤ 1` for `j = 0`!
        by_cases hj : j = 0
        · subst hj; simp
        · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
            have : (1 : ℤ) ≤ |j| := by rw [le_abs]; omega
            exact_mod_cast this
          have hj2 : |(j : ℝ)| ≤ (j : ℝ) ^ 2 := by nlinarith [sq_abs (j : ℝ), hj1]
          have : Real.pi ^ 2 * C_low / 2 * |(j : ℝ)| ≤ Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hj2 (by positivity)
          linarith
      have hsplit : Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2) =
          Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) *
          Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul : Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * (Real.pi ^ 2 * C_low / 2 * |(j : ℝ)|) ≤ 1 := by
        calc Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * (Real.pi ^ 2 * C_low / 2 * |(j : ℝ)|)
            ≤ Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) *
                Real.exp (Real.pi ^ 2 * C_low / 2 * (j : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
          _ = Real.exp 0 := by rw [← Real.exp_add]; congr 1; ring
          _ = 1 := Real.exp_zero
      have hpos_c : 0 < Real.pi ^ 2 * C_low := by positivity
      calc |(j : ℝ)| * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)
          = (2 / (Real.pi ^ 2 * C_low)) * Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) *
              (Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * (Real.pi ^ 2 * C_low / 2 * |(j : ℝ)|)) := by
              rw [hsplit]; field_simp [hpos_c.ne']
        _ ≤ (2 / (Real.pi ^ 2 * C_low)) * Real.exp (-(Real.pi ^ 2 * C_low / 2) * (j : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = _ := mul_one _
    refine ((hs0.mul_left Real.pi).add (hs1.mul_left (2 * Real.pi))).congr fun j => by ring
  let B2 : ℝ := 3 * (3 * Real.pi * ‖S‖ / (2 * Real.pi * β) * Real.exp (3 * Real.pi * ‖S‖ / (2 * Real.pi * β))) +
      (‖S‖ / (2 * Real.pi * β)) * Real.exp (Real.pi * ‖S‖ / (2 * Real.pi * β)) *
        ∑' j : ℤ, (Real.pi + 2 * Real.pi * |(j : ℝ)|) * Real.exp (-(Real.pi ^ 2 * C_low) * (j : ℝ) ^ 2)
  -- Show `‖EWindowReg / pref_0 - 1‖ → 0`
  have hpref0 : Tendsto (fun P2 : ℕ =>
      Complex.exp (cSqSum c / (2 * (β : ℂ)) -
        (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop
      (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
    rw [windowOpenExp_expObs P1 hβ 0 c]
    simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero]
    have hsub : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
      (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
    have hs := (tendsto_const_nhds (x := cSqSum c / (2 * (β : ℂ)))).sub hsub
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hs
  -- Actually prove `‖EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c) - windowOpenExp P1 β 0 (expObs c)‖ → 0`
  -- by bounding BOTH branches directly in terms of `1 / (P1 + P2)` and `kappaFin (P1 + P2) β (σ P2)`!
  have hmain_diff : Tendsto (fun P2 : ℕ =>
      EWindowReg P1 P2 β γ (gaussReg (σ P2)) (expObs c) -
        Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop (𝓝 0) := by
    -- Bound the ratio minus 1 by `B1 / M + B2 * κ + ...`!
    -- Even cleaner: compare `EWindowReg` with `pref_M` (primal for `σ ≤ 1`) vs `pref_dual` (dual for `1 < σ`)!
    have hpref_diff : Tendsto (fun P2 : ℕ =>
        Complex.exp (cSqSum c / (2 * (β : ℂ)) -
            ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
              (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) -
        Complex.exp (cSqSum c / (2 * (β : ℂ)) -
            (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop (𝓝 0) := by
      have hpref1 : Tendsto (fun P2 : ℕ =>
          Complex.exp (cSqSum c / (2 * (β : ℂ)) -
            ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
              (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))) atTop (𝓝 (windowOpenExp P1 β 0 (expObs c))) := by
        rw [windowOpenExp_expObs P1 hβ 0 c]
        simp only [Complex.ofReal_zero, zero_div, mul_zero, zero_mul, add_zero]
        have h0 : Tendsto (fun P2 : ℕ =>
            ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
              (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) := by
          have h1 : Tendsto (fun P2 : ℕ => ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ)) atTop (𝓝 1) := by
            rw [← Complex.ofReal_one]
            exact (Complex.continuous_ofReal.tendsto 1).comp
              (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hκ_lim)
          have h2 : Tendsto (fun P2 : ℕ => (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) atTop (𝓝 0) :=
            (tendsto_div_add_natCast_complex ((cSum c) ^ 2 / (2 * (β : ℂ))) P1).congr fun P2 => by rw [div_div]
          have hm := h1.mul h2; rw [mul_zero] at hm
          exact hm.congr fun P2 => by ring
        have hs := (tendsto_const_nhds (x := cSqSum c / (2 * (β : ℂ)))).sub h0
        simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hs
      simpa using hpref1.sub hpref0
    -- Uniform bound on `‖pref_0‖` and `‖pref_1‖`
    let Mpref : ℝ := Real.exp (‖cSqSum c‖ / (2 * β) + ‖S‖ ^ 2 / (2 * β))
    have hMpref_pos : 0 < Mpref := Real.exp_pos _
    have hzero_ub : Tendsto (fun P2 : ℕ =>
        Mpref * (B1 / ((P1 + P2 : ℕ) : ℝ) + B2 * kappaFin (P1 + P2) β (σ P2)) +
          ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) -
              ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
                (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) -
            Complex.exp (cSqSum c / (2 * (β : ℂ)) -
              (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun P2 : ℕ => B1 / ((P1 + P2 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_const_left_nat P1))
      have h2 : Tendsto (fun P2 : ℕ => B2 * kappaFin (P1 + P2) β (σ P2)) atTop (𝓝 0) := by
        simpa using hκ_lim.const_mul B2
      have h3 := ((h1.add h2).const_mul Mpref).add hpref_diff.norm
      simpa using h3
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero_ub
    filter_upwards [eventually_ge_atTop 1, hκ_lim.eventually (Iio_mem_nhds hκ_small)] with P2 hP2 hκ_lt
    have hMpos : (0 : ℝ) < ((P1 + P2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < P1 + P2)
    have hMge1 : (1 : ℝ) ≤ ((P1 + P2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ P1 + P2)
    have hκb := kappaFin_bounds (by omega : 1 ≤ P1 + P2) hβ (hσ_pos P2)
    have hB1_nn : 0 ≤ B1 := by
      dsimp only [B1]
      refine div_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun q => mul_nonneg (gaussReg_nonneg 1 q) (abs_nonneg _))) hc0_pos.le
    have hB2_nn : 0 ≤ B2 := by
      dsimp only [B2]
      refine add_nonneg (by positivity) (mul_nonneg (by positivity) (tsum_nonneg fun j => by positivity))
    -- Bounds on `‖pref_0‖ ≤ Mpref` and `‖pref_1‖ ≤ Mpref`
    have hpref_le : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
        ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          (lam : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ ≤ Mpref := by
      intro lam hlam0 hlam1
      rw [Complex.norm_exp]
      dsimp only [Mpref]
      refine Real.exp_le_exp.mpr ?_
      calc (cSqSum c / (2 * (β : ℂ)) - (lam : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))).re
          ≤ ‖cSqSum c / (2 * (β : ℂ)) - (lam : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))‖ :=
            Complex.re_le_norm _
        _ ≤ ‖cSqSum c / (2 * (β : ℂ))‖ + ‖(lam : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))‖ :=
            norm_sub_le _ _
        _ = ‖cSqSum c‖ / (2 * β) + lam * ‖S‖ ^ 2 / (2 * β * ((P1 + P2 : ℕ) : ℝ)) := by
            simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hlam0, Complex.norm_natCast, S]
        _ ≤ ‖cSqSum c‖ / (2 * β) + 1 * ‖S‖ ^ 2 / (2 * β * 1) := by
            gcongr
        _ = ‖cSqSum c‖ / (2 * β) + ‖S‖ ^ 2 / (2 * β) := by ring
    by_cases hσ1 : σ P2 ≤ 1
    · -- **Branch 1 (`σ P2 ≤ 1`):** primal `q`-sum!
      rw [EWindowReg_expObs_eq hP1 hP2 hβ γ (gaussReg (σ P2)) c]
      let Num := ∑' q : ℤ, (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β S q)
      let Den := ∑' q : ℤ, (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q)
      -- Identify `Den = regGen (gaussReg s_eff) γ` where `s_eff = 1 / √(1/σ² + 4 π² β / M) ≤ σ ≤ 1`!
      let s_eff : ℝ := (Real.sqrt (1 / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)))⁻¹
      have harg_pos : 0 < 1 / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ) := by
        have := hσ_pos P2; positivity
      have hs_eff_pos : 0 < s_eff := inv_pos.mpr (Real.sqrt_pos.mpr harg_pos)
      have hs_eff_le : s_eff ≤ 1 := by
        have hge : 1 ≤ 1 / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ) := by
          have h1 : 1 ≤ 1 / (σ P2) ^ 2 := by
            rw [le_div_iff₀ (pow_pos (hσ_pos P2) 2)]
            nlinarith [hσ_pos P2]
          have h2 : 0 ≤ 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ) := by positivity
          linarith
        dsimp only [s_eff]
        rw [inv_le_one₀ (Real.sqrt_pos.mpr harg_pos)]
        exact Real.one_le_sqrt.mpr hge
      have hDen_eq : Den = regGen (gaussReg s_eff) γ := by
        dsimp only [Den]; unfold regGen gaussReg latExpArg
        refine tsum_congr fun q => ?_
        rw [mul_right_comm]
        congr 1
        have hzero_arg : (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ) +
            2 * (Real.pi : ℂ) * 0 * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) =
            (((-(2 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ)) * (q : ℝ) ^ 2 : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hzero_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        have hs_sq : s_eff ^ 2 = (1 / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))⁻¹ := by
          dsimp only [s_eff]; rw [inv_pow, Real.sq_sqrt harg_pos.le]
        rw [hs_sq]; field_simp [(hσ_pos P2).ne', hMpos.ne', harg_pos.ne']; ring
      have hDen_lb : c0 ≤ ‖Den‖ := by
        rw [hDen_eq]
        exact (hc0_lb hs_eff_pos hs_eff_le γ).trans (Complex.re_le_norm _)
      have hDen_ne : Den ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc0_pos hDen_lb)
      -- Bound `‖Num - Den‖` using `gaussReg (σ P2) q ≤ gaussReg 1 q` and FTC bound on `exp(2 π S q / M) - 1`
      have hsum_num : Summable (fun q : ℤ => (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β S q)) := by
        refine Summable.of_norm_bounded ((gaussReg_summable (hσ_pos P2)).mul_right (Real.exp (S.re ^ 2 / (2 * β)))) fun q => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussReg_nonneg _ q),
          show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_exp_latExpArg_le (by omega) hβ S q) (gaussReg_nonneg _ q)
      have hsum_den : Summable (fun q : ℤ => (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
          Complex.exp (latExpArg (P1 + P2) β 0 q)) := by
        refine Summable.of_norm_bounded ((gaussReg_summable (hσ_pos P2)).mul_right (Real.exp ((0 : ℂ).re ^ 2 / (2 * β)))) fun q => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussReg_nonneg _ q),
          show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
          norm_exp_I_mul_real, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_exp_latExpArg_le (by omega) hβ 0 q) (gaussReg_nonneg _ q)
      have hdiff_bd : ‖Num - Den‖ ≤
          (2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) * ∑' q : ℤ, gaussReg 1 q * |(q : ℝ)|) /
            ((P1 + P2 : ℕ) : ℝ) := by
        dsimp only [Num, Den]
        rw [← hsum_num.tsum_sub hsum_den]
        have hterm_le : ∀ q : ℤ,
            ‖(gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                Complex.exp (latExpArg (P1 + P2) β S q) -
              (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                Complex.exp (latExpArg (P1 + P2) β 0 q)‖ ≤
            (2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) / ((P1 + P2 : ℕ) : ℝ)) *
              (gaussReg 1 q * |(q : ℝ)|) := by
          intro q
          have hfac : (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                Complex.exp (latExpArg (P1 + P2) β S q) -
              (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                Complex.exp (latExpArg (P1 + P2) β 0 q) =
              (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                (Complex.exp (latExpArg (P1 + P2) β 0 q) *
                  (Complex.exp (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) - 1)) := by
            unfold latExpArg
            rw [mul_sub, mul_one, ← Complex.exp_add]
            simp only [mul_zero, zero_mul, zero_div, add_zero]
            ring
          rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (gaussReg_nonneg _ q),
            show Complex.I * (γ : ℂ) * (q : ℂ) = Complex.I * ((γ * (q : ℝ) : ℝ) : ℂ) by push_cast; ring,
            norm_exp_I_mul_real, mul_one]
          have hgauss_le : gaussReg (σ P2) q ≤ gaussReg 1 q := by
            unfold gaussReg
            refine Real.exp_le_exp.mpr ?_
            have hσp := hσ_pos P2
            have h1 : (σ P2) ^ 2 ≤ 1 ^ 2 := by nlinarith
            have hdiv := div_le_div_of_nonneg_left (sq_nonneg (q : ℝ)) (by positivity : 0 < 2 * (σ P2) ^ 2)
              (by nlinarith : 2 * (σ P2) ^ 2 ≤ 2 * 1 ^ 2)
            rw [neg_div, neg_div]; linarith
          -- FTC bound on `exp(latExpArg 0 q) * (exp(2 π S q / M) - 1)`!
          -- Note `‖exp(a) * (exp(b) - 1)‖ = exp(a.re) * ‖exp(b) - 1‖ ≤ ‖b‖ * exp(max (a.re + b.re) a.re) ≤ ‖b‖ * exp(S.re^2/(2β))`!
          have hftc := norm_exp_sub_one_le_mul_exp_max (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ))
          have hnorm_b : ‖2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)‖ =
              2 * Real.pi * ‖S‖ * |(q : ℝ)| / ((P1 + P2 : ℕ) : ℝ) := by
            rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, Complex.norm_natCast]
          have ha_re : (latExpArg (P1 + P2) β 0 q).re = -(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ) := by
            unfold latExpArg
            simp only [mul_zero, zero_mul, zero_div, add_zero]
            have : ((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ) =
                (((-(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) := by push_cast; rfl
            rw [this, Complex.ofReal_re]
          have hb_re : (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)).re =
              2 * Real.pi * S.re * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) := by
            rw [show 2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ) =
              (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) * S by push_cast; ring,
              Complex.re_ofReal_mul]; ring
          have hexp_prod : ‖Complex.exp (latExpArg (P1 + P2) β 0 q)‖ *
              Real.exp (max (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)).re 0) ≤
              Real.exp (S.re ^ 2 / (2 * β)) := by
            rw [Complex.norm_exp, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            rw [add_max, add_zero]
            refine max_le ?_ ?_
            · have hsum_re : (latExpArg (P1 + P2) β 0 q).re +
                  (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)).re =
                  (latExpArg (P1 + P2) β S q).re := by
                rw [ha_re, hb_re]
                have := latExpArg_re_le (M := P1 + P2) (by omega) hβ S q
                unfold latExpArg
                rw [Complex.add_re, show (((-(2 * Real.pi ^ 2 * β) : ℝ) : ℂ) * (q : ℂ) ^ 2 / ((P1 + P2 : ℕ) : ℂ)) =
                  (((-(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
                  Complex.ofReal_re, show 2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ) =
                  (((2 * Real.pi * (q : ℝ) / ((P1 + P2 : ℕ) : ℝ) : ℝ) : ℂ)) * S by push_cast; ring,
                  Complex.re_ofReal_mul]; ring
              rw [hsum_re]
              exact (latExpArg_re_le (by omega) hβ S q).trans
                (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith))
            · rw [ha_re]
              have hneg : -(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ) ≤ 0 := by
                have hposq : 0 ≤ 2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ) := by positivity
                have hrewq : -(2 * Real.pi ^ 2 * β) * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ) =
                    -(2 * Real.pi ^ 2 * β * (q : ℝ) ^ 2 / ((P1 + P2 : ℕ) : ℝ)) := by ring
                rw [hrewq]; linarith
              exact hneg.trans (by positivity)
          have hcore : ‖Complex.exp (latExpArg (P1 + P2) β 0 q)‖ *
              ‖Complex.exp (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) - 1‖ ≤
              2 * Real.pi * ‖S‖ * |(q : ℝ)| / ((P1 + P2 : ℕ) : ℝ) * Real.exp (S.re ^ 2 / (2 * β)) := by
            calc ‖Complex.exp (latExpArg (P1 + P2) β 0 q)‖ *
                  ‖Complex.exp (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) - 1‖
                ≤ ‖Complex.exp (latExpArg (P1 + P2) β 0 q)‖ *
                  (‖2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)‖ *
                    Real.exp (max (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)).re 0)) :=
                  mul_le_mul_of_nonneg_left hftc (norm_nonneg _)
              _ = (2 * Real.pi * ‖S‖ * |(q : ℝ)| / ((P1 + P2 : ℕ) : ℝ)) *
                  (‖Complex.exp (latExpArg (P1 + P2) β 0 q)‖ *
                    Real.exp (max (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)).re 0)) := by
                  rw [hnorm_b]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hexp_prod (by positivity)
          calc gaussReg (σ P2) q * (‖Complex.exp (latExpArg (P1 + P2) β 0 q)‖ *
                ‖Complex.exp (2 * (Real.pi : ℂ) * S * (q : ℂ) / ((P1 + P2 : ℕ) : ℂ)) - 1‖)
              ≤ gaussReg 1 q * (2 * Real.pi * ‖S‖ * |(q : ℝ)| / ((P1 + P2 : ℕ) : ℝ) *
                  Real.exp (S.re ^ 2 / (2 * β))) :=
                mul_le_mul hgauss_le hcore (by positivity) (gaussReg_nonneg 1 q)
            _ = _ := by ring
        have hdom_sum : Summable (fun q : ℤ =>
            (2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) / ((P1 + P2 : ℕ) : ℝ)) *
              (gaussReg 1 q * |(q : ℝ)|)) := hgauss1_m1.mul_left _
        have hfn : Summable (fun q : ℤ =>
            ‖(gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                Complex.exp (latExpArg (P1 + P2) β S q) -
              (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                Complex.exp (latExpArg (P1 + P2) β 0 q)‖) :=
          hdom_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
        calc ‖∑' q : ℤ, ((gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                  Complex.exp (latExpArg (P1 + P2) β S q) -
                (gaussReg (σ P2) q : ℂ) * Complex.exp (Complex.I * (γ : ℂ) * (q : ℂ)) *
                  Complex.exp (latExpArg (P1 + P2) β 0 q))‖
            ≤ ∑' q : ℤ, (2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) / ((P1 + P2 : ℕ) : ℝ)) *
                (gaussReg 1 q * |(q : ℝ)|) :=
              (norm_tsum_le_tsum_norm hfn).trans (hfn.tsum_le_tsum hterm_le hdom_sum)
          _ = _ := by rw [tsum_mul_left]; ring
      have hratio_bd : ‖Num / Den - 1‖ ≤ B1 / ((P1 + P2 : ℕ) : ℝ) := by
        rw [div_sub_one hDen_ne, norm_div]
        have hnum_nn : 0 ≤ (2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) *
            ∑' q : ℤ, gaussReg 1 q * |(q : ℝ)|) / ((P1 + P2 : ℕ) : ℝ) :=
          div_nonneg (mul_nonneg (by positivity)
            (tsum_nonneg fun q => mul_nonneg (gaussReg_nonneg 1 q) (abs_nonneg _))) hMpos.le
        calc ‖Num - Den‖ / ‖Den‖
            ≤ ((2 * Real.pi * ‖S‖ * Real.exp (S.re ^ 2 / (2 * β)) * ∑' q : ℤ, gaussReg 1 q * |(q : ℝ)|) /
                ((P1 + P2 : ℕ) : ℝ)) / c0 :=
              div_le_div₀ hnum_nn hdiff_bd hc0_pos hDen_lb
          _ = B1 / ((P1 + P2 : ℕ) : ℝ) := by dsimp only [B1]; ring
      have hfac_sub : Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
            (Num / Den) -
          Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) =
          Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
            (Num / Den - 1) := by ring
      change ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) *
          (Num / Den) -
        Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ ≤ _
      rw [hfac_sub, norm_mul]
      have hp0 : ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) - (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ ≤ Mpref := by
        simpa using hpref_le 1 zero_le_one le_rfl
      have hmul := mul_le_mul hp0 hratio_bd (norm_nonneg _) hMpref_pos.le
      have hrest : 0 ≤ Mpref * (B2 * kappaFin (P1 + P2) β (σ P2)) +
          ‖Complex.exp (cSqSum c / (2 * (β : ℂ)) -
              ((1 - kappaFin (P1 + P2) β (σ P2) : ℝ) : ℂ) * (cSum c) ^ 2 /
                (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ))) -
            Complex.exp (cSqSum c / (2 * (β : ℂ)) -
              (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))‖ := by
        exact add_nonneg (mul_nonneg hMpref_pos.le (mul_nonneg hB2_nn hκb.1.le)) (norm_nonneg _)
      linarith
    · -- **Branch 2 (`1 < σ P2`):** dual `m`-sum via `part4_lattice_gauss_large_sigma_ratio_bound`!
      push Not at hσ1
      rw [EWindowReg_gauss_eq_dual hP1 hP2 hβ (hσ_pos P2) γ c]
      let C := cGauss (P1 + P2) β (σ P2)
      let κ := kappaFin (P1 + P2) β (σ P2)
      have hC_ge : C_low ≤ C := by
        dsimp only [C_low, C, cGauss]
        have h1 : 1 / (σ P2) ^ 2 ≤ 1 := by
          rw [div_le_one (pow_pos (hσ_pos P2) 2)]; nlinarith
        have h2 : 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ) ≤ 4 * Real.pi ^ 2 * β :=
          div_le_self (by positivity) hMge1
        have hrew : ((P1 + P2 : ℕ) : ℝ) * (σ P2) ^ 2 / (2 * (((P1 + P2 : ℕ) : ℝ) + 4 * Real.pi ^ 2 * β * (σ P2) ^ 2)) =
            1 / (2 * (1 / (σ P2) ^ 2 + 4 * Real.pi ^ 2 * β / ((P1 + P2 : ℕ) : ℝ))) := by
          field_simp [hMpos.ne', (hσ_pos P2).ne']
        rw [hrew]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hκ_le_half : κ ≤ 1 / 2 := le_trans hκ_lt.le (min_le_left _ _)
      have hκ_le_tail : κ ≤ Real.pi ^ 2 * C_low * β / (‖S‖ + 1) := le_trans hκ_lt.le (min_le_right _ _)
      have hratio_bd := part4_lattice_gauss_large_sigma_ratio_bound (γ := γ) hβ S hκb.1 hC_ge hκ_le_half hκ_le_tail
      let pref1 := Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          ((1 - κ : ℝ) : ℂ) * (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
      let pref0 := Complex.exp (cSqSum c / (2 * (β : ℂ)) -
          (cSum c) ^ 2 / (2 * (β : ℂ) * ((P1 + P2 : ℕ) : ℂ)))
      let rat := (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ) *
            Complex.exp (Complex.I * ((κ * (γ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi * β) : ℝ) : ℂ) * S)) /
          (∑' m : ℤ, (Real.exp (-C * (γ + 2 * Real.pi * (m : ℝ)) ^ 2) : ℂ))
      have htri : pref1 * rat - pref0 = pref1 * (rat - 1) + (pref1 - pref0) := by ring
      change ‖pref1 * rat - pref0‖ ≤ _
      rw [htri]
      have hp1 : ‖pref1‖ ≤ Mpref := hpref_le (1 - κ) (by linarith [hκb.2]) (by linarith [hκb.1])
      have h1 : ‖pref1 * (rat - 1)‖ ≤ Mpref * (B2 * κ) := by
        rw [norm_mul]; exact mul_le_mul hp1 hratio_bd (norm_nonneg _) hMpref_pos.le
      have h2 := norm_add_le (pref1 * (rat - 1)) (pref1 - pref0)
      have hpos_b1 : 0 ≤ Mpref * (B1 / ((P1 + P2 : ℕ) : ℝ)) :=
        mul_nonneg hMpref_pos.le (div_nonneg hB1_nn hMpos.le)
      linarith
  have hfinal := hmain_diff.add hpref0
  rw [zero_add] at hfinal
  exact hfinal.congr fun P2 => sub_add_cancel _ _

/-- **Part (4) Model 1 — Branch-cut zero-numerator witness (`γ = π`):**
for `1 ≤ P1, 0 < β, 0 < α`, and positive `σ : ℕ → ℝ` with `(σ P2)² / P2 → α`, choosing `c` with
`cSum c = ((Real.pi * β / kappaEff α β : ℝ) : ℂ)` makes
`EWindowReg P1 P2 β π (gaussReg (σ P2)) (expObs c) → 0` through the numerator factor
`cos(π/2) = 0` in the branch-cut limit. -/
theorem part4_lattice_gauss_branch_cut_zero_num_witness {P1 : ℕ} (hP1 : 1 ≤ P1) {β α : ℝ}
    (hβ : 0 < β) (hα : 0 < α) {σ : ℕ → ℝ} (hσ_pos : ∀ P2, 0 < σ P2)
    (hscale : Tendsto (fun P2 : ℕ => (σ P2) ^ 2 / (P2 : ℝ)) atTop (𝓝 α))
    (c : Fin P1 → ℂ) (hcSum : cSum c = ((Real.pi * β / kappaEff α β : ℝ) : ℂ)) :
    Tendsto (fun P2 : ℕ => EWindowReg P1 P2 β Real.pi (gaussReg (σ P2)) (expObs c)) atTop (𝓝 0) := by
  have h := part4_lattice_gauss_branch_cut_finite hP1 hβ hα 0 hσ_pos hscale c
  simp only [Int.cast_zero, mul_zero, zero_add, one_mul] at h
  have hκ_pos : 0 < kappaEff α β := by unfold kappaEff; positivity
  have harg : ((kappaEff α β : ℂ) * cSum c) / (2 * (β : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by
    rw [hcSum]
    have hκC : (kappaEff α β : ℂ) ≠ 0 := by exact_mod_cast hκ_pos.ne'
    have hβC : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    push_cast; field_simp [hκC, hβC]
  rw [harg, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero] at h
  exact h

/-! ## Section 5B: Part (4) — Model 2 (Bessel Convolution Model, Gaussian Width Scaling `σ(x)² / x → α ∈ [0, ∞]`) -/

/-- `2π`-periodicity of `Real.cos` under integer multiples of `2π`. -/
lemma cos_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    Real.cos (t + 2 * Real.pi * (k : ℝ)) = Real.cos t := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_cos, Complex.ofReal_cos, Complex.cos, Complex.cos]
  apply congrArg (· / 2)
  have h1 : ((t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + ((k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  have h2 : -((t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      -(t : ℂ) * Complex.I + (((-k : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add, cexp_int_mul_two_pi_I k, cexp_int_mul_two_pi_I (-k),
    mul_one, mul_one]

/-- `2π`-periodicity of `localGen u`. -/
lemma localGen_add_int_mul_two_pi (u : ℤ → ℂ) (t : ℝ) (k : ℤ) :
    localGen u (t + 2 * Real.pi * (k : ℝ)) = localGen u t := by
  unfold localGen
  refine tsum_congr fun j => ?_
  have hexp : Complex.I * (j : ℂ) * ((t + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
      Complex.I * (j : ℂ) * (t : ℂ) + (((j * k : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, cexp_int_mul_two_pi_I (j * k), mul_one]

/-- `2π`-periodicity of `besselNumReg` in `γ`. -/
lemma besselNumReg_periodic_gamma (x γ : ℝ) (k : ℤ) (r : ℤ → ℝ) (u : ℤ → ℂ) :
    besselNumReg x (γ + 2 * Real.pi * (k : ℝ)) r u = besselNumReg x γ r u := by
  unfold besselNumReg
  refine tsum_congr fun q => ?_
  have hexp : Complex.I * ((γ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * (q : ℂ) =
      Complex.I * (γ : ℂ) * (q : ℂ) + (((k * q : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, cexp_int_mul_two_pi_I (k * q), mul_one]

/-- `besselNumReg` depends on `γ` only through `wrap γ`. -/
lemma besselNumReg_wrap_gamma (x γ : ℝ) (r : ℤ → ℝ) (u : ℤ → ℂ) :
    besselNumReg x γ r u = besselNumReg x (wrap γ) r u := by
  obtain ⟨k, hk⟩ := wrap_sub_eq_int_mul γ
  have hγ : γ = wrap γ + 2 * Real.pi * (k : ℝ) := by linarith
  conv_lhs => rw [hγ]
  exact besselNumReg_periodic_gamma x (wrap γ) k r u

/-- `besselExpReg` depends on `γ` only through `wrap γ`. -/
lemma besselExpReg_wrap_gamma (x γ : ℝ) (r : ℤ → ℝ) (u v : ℤ → ℂ) :
    besselExpReg x γ r u v = besselExpReg x (wrap γ) r u v := by
  unfold besselExpReg
  rw [besselNumReg_wrap_gamma x γ r u, besselNumReg_wrap_gamma x γ r v]

/-- Global Lebesgue integrability of the unwrapped Gaussian-Bessel integrand on `ℝ`. -/
lemma integrable_bessel_gauss_general (Λ b a γ : ℝ) (ha : 0 < a) (hΛ : 0 < Λ)
    {H : ℝ → ℂ} (hH_cont : Continuous H) {M : ℝ} (hH_bd : ∀ s, ‖H s‖ ≤ M) :
    Integrable (fun s : ℝ =>
      (Real.exp (Λ * (b * Real.cos s - (a / 2) * (s - γ) ^ 2)) : ℂ) * H s) volume := by
  have hcont : Continuous (fun s : ℝ =>
      (Real.exp (Λ * (b * Real.cos s - (a / 2) * (s - γ) ^ 2)) : ℂ) * H s) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const.mul Real.continuous_cos).sub
        (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))))).mul hH_cont
  have hgauss : Integrable (fun s : ℝ =>
      (Real.exp (Λ * |b|) * max M 0) * Real.exp (-(Λ * a / 2) * (s - γ) ^ 2)) volume :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < Λ * a / 2)).comp_sub_right γ).const_mul _
  refine hgauss.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcos : Λ * (b * Real.cos s - (a / 2) * (s - γ) ^ 2) ≤ Λ * |b| + -(Λ * a / 2) * (s - γ) ^ 2 := by
    have hb : b * Real.cos s ≤ |b| := by
      calc b * Real.cos s ≤ |b * Real.cos s| := le_abs_self _
        _ = |b| * |Real.cos s| := abs_mul _ _
        _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg _)
        _ = |b| := mul_one _
    have hmul : Λ * (b * Real.cos s) ≤ Λ * |b| := mul_le_mul_of_nonneg_left hb hΛ.le
    linarith
  have hexp : Real.exp (Λ * (b * Real.cos s - (a / 2) * (s - γ) ^ 2)) ≤
      Real.exp (Λ * |b|) * Real.exp (-(Λ * a / 2) * (s - γ) ^ 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hcos
  calc Real.exp (Λ * (b * Real.cos s - (a / 2) * (s - γ) ^ 2)) * ‖H s‖
      ≤ (Real.exp (Λ * |b|) * Real.exp (-(Λ * a / 2) * (s - γ) ^ 2)) * max M 0 :=
        mul_le_mul hexp ((hH_bd s).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- **Exact unwrapped full-line integral identity for Model 2 with Gaussian regulator `gaussReg σ`:**
for `x γ : ℝ`, `0 < σ`, and `u ∈ ℓ¹(ℤ)`,
`besselNumReg x γ (gaussReg σ) u = (σ / √(2 π)) * ∫ s : ℝ, exp(x cos s - (σ² / 2)(s - γ)²) * localGen u s`. -/
theorem besselNumReg_gauss_eq_unwrapped_integral (x γ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {u : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) :
    besselNumReg x γ (gaussReg σ) u =
      ((σ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ s : ℝ, (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℂ) * localGen u s := by
  let g : ℝ → ℂ := fun s =>
    (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℂ) * localGen u s
  have hg_int : Integrable g volume := by
    have h := integrable_bessel_gauss_general 1 x (σ ^ 2) γ (pow_pos hσ 2) zero_lt_one
      (continuous_localGen hu) (norm_localGen_le hu)
    exact h.congr (Filter.Eventually.of_forall fun s => by dsimp only [g]; rw [one_mul])
  have htsum_int : ∫ s : ℝ, g s = ∑' k : ℤ, ∫ s in villainShiftInterval k, g s := by
    rw [← MeasureTheory.setIntegral_univ, ← villainShiftInterval_iUnion,
      MeasureTheory.integral_iUnion villainShiftInterval_measurable villainShiftInterval_disjoint
        hg_int.integrableOn]
  have hshift : ∀ k : ℤ, ∫ s in villainShiftInterval k, g s =
      ∫ t in Set.Ioc (-Real.pi) Real.pi,
        (Real.exp (x * Real.cos t - (σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) : ℂ) *
          localGen u t := by
    intro k
    have hmp := MeasureTheory.measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))
    have h1 := hmp.setIntegral_preimage_emb (measurableEmbedding_addRight _) g (villainShiftInterval k)
    rw [villainShiftInterval_preimage k] at h1
    rw [← h1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp only [g]
    rw [cos_add_int_mul_two_pi t k, localGen_add_int_mul_two_pi u t k]
  have hswap : ∫ t in Set.Ioc (-Real.pi) Real.pi,
      ∑' k : ℤ, (Real.exp (x * Real.cos t - (σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) : ℂ) *
        localGen u t =
      ∑' k : ℤ, ∫ t in Set.Ioc (-Real.pi) Real.pi,
        (Real.exp (x * Real.cos t - (σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) : ℂ) *
          localGen u t := by
    refine MeasureTheory.integral_tsum (fun k => ?_) ?_
    · exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const.mul Real.continuous_cos).sub
          (continuous_const.mul (((continuous_id.add continuous_const).sub continuous_const).pow 2))))).mul
        (continuous_localGen hu)).aestronglyMeasurable
    · have hnorm_eq : ∀ k : ℤ,
          ∫⁻ t in Set.Ioc (-Real.pi) Real.pi,
              ‖(Real.exp (x * Real.cos t - (σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) : ℂ) *
                localGen u t‖ₑ =
            ∫⁻ s in villainShiftInterval k, ‖g s‖ₑ := by
        intro k
        have hmp := MeasureTheory.measurePreserving_add_right volume (2 * Real.pi * (k : ℝ))
        have h1 := hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight _)
          (fun s => ‖g s‖ₑ) (villainShiftInterval k)
        rw [villainShiftInterval_preimage k] at h1
        rw [← h1]
        refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
        dsimp only [g]
        rw [cos_add_int_mul_two_pi t k, localGen_add_int_mul_two_pi u t k]
      simp_rw [hnorm_eq]
      rw [← MeasureTheory.lintegral_iUnion villainShiftInterval_measurable villainShiftInterval_disjoint,
        villainShiftInterval_iUnion, MeasureTheory.Measure.restrict_univ]
      exact hg_int.2.ne
  rw [besselNumReg_eq_integral x γ (gaussReg_nonneg σ) (gaussReg_summable hσ) hu]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hconst_eq : (1 / (2 * (Real.pi : ℂ))) * ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) =
      ((σ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hR : (1 / (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) * σ) = σ / Real.sqrt (2 * Real.pi) := by
      have hsq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt h2pi_pos.le
      have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
      field_simp [hne, h2pi_pos.ne']
      nlinarith [hsq]
    rw [← hR]; push_cast; ring
  have hinner_eq : ∫ t in Set.Ioc (-Real.pi) Real.pi,
        (Real.exp (x * Real.cos t) : ℂ) * regGen (gaussReg σ) (γ - t) * localGen u t =
      ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) * ∫ s : ℝ, g s := by
    rw [htsum_int]
    simp_rw [hshift]
    rw [← hswap, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [regGen_gaussReg hσ (γ - t)]
    have htsum_eq : (∑' m : ℤ, Real.exp (-(σ ^ 2 / 2) * (γ - t + 2 * Real.pi * (m : ℝ)) ^ 2)) =
        ∑' k : ℤ, Real.exp (-(σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) := by
      let F : ℤ → ℝ := fun m => Real.exp (-(σ ^ 2 / 2) * (γ - t + 2 * Real.pi * (m : ℝ)) ^ 2)
      change (∑' m : ℤ, F m) = _
      rw [← negIntEquiv.tsum_eq F]
      refine tsum_congr fun k => ?_
      dsimp only [F, negIntEquiv, Equiv.coe_fn_mk]
      congr 1; push_cast; ring
    rw [htsum_eq, Complex.ofReal_mul, Complex.ofReal_tsum]
    have hmul_in : (Real.exp (x * Real.cos t) : ℂ) *
          (((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) *
            ∑' k : ℤ, (Real.exp (-(σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) : ℂ)) *
          localGen u t =
        ((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) *
          ((Real.exp (x * Real.cos t) : ℂ) *
            ((∑' k : ℤ, (Real.exp (-(σ ^ 2 / 2) * (t + 2 * Real.pi * (k : ℝ) - γ) ^ 2) : ℂ)) *
              localGen u t)) := by ring
    rw [hmul_in]
    apply congrArg (((Real.sqrt (2 * Real.pi) * σ : ℝ) : ℂ) * ·)
    rw [← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [hinner_eq, ← mul_assoc, hconst_eq]

/-- Ratio form of `besselExpReg` with Gaussian regulator `gaussReg σ` (`0 < σ`, `u, v ∈ ℓ¹(ℤ)`). -/
lemma besselExpReg_gauss_eq_unwrapped_ratio (x γ : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖)) :
    besselExpReg x γ (gaussReg σ) u v =
      (∫ s : ℝ, (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℂ) * localGen u s) /
      (∫ s : ℝ, (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℂ) * localGen v s) := by
  unfold besselExpReg
  rw [besselNumReg_gauss_eq_unwrapped_integral x γ hσ hu,
    besselNumReg_gauss_eq_unwrapped_integral x γ hσ hv]
  have hc_ne : ((σ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hσ (Real.sqrt_pos.mpr (by positivity))).ne'
  exact mul_div_mul_left _ _ hc_ne

/-- Reflection identity at `γ = π` (for `0 < σ`, `u ∈ ℓ¹(ℤ)`): folds the full-line integral onto
`Set.Iic Real.pi` with symmetrized integrand `localGen u s + localGen u (-s)`. -/
lemma bessel_gauss_integral_pi_fold (x : ℝ) {σ : ℝ} (hσ : 0 < σ)
    {u : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) :
    (∫ s : ℝ, (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - Real.pi) ^ 2) : ℂ) * localGen u s) =
      ∫ s in Set.Iic Real.pi,
        (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - Real.pi) ^ 2) : ℂ) *
          (localGen u s + localGen u (-s)) := by
  let g : ℝ → ℂ := fun s =>
    (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - Real.pi) ^ 2) : ℂ) * localGen u s
  let gNeg : ℝ → ℂ := fun s =>
    (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - Real.pi) ^ 2) : ℂ) * localGen u (-s)
  have hg_int : Integrable g volume := by
    have h := integrable_bessel_gauss_general 1 x (σ ^ 2) Real.pi (pow_pos hσ 2) zero_lt_one
      (continuous_localGen hu) (norm_localGen_le hu)
    exact h.congr (Filter.Eventually.of_forall fun s => by dsimp only [g]; rw [one_mul])
  have hgNeg_int : Integrable gNeg volume := by
    have h := integrable_bessel_gauss_general 1 x (σ ^ 2) Real.pi (pow_pos hσ 2) zero_lt_one
      ((continuous_localGen hu).comp continuous_neg) (fun s => norm_localGen_le hu (-s))
    exact h.congr (Filter.Eventually.of_forall fun s => by dsimp only [gNeg, Function.comp_apply]; rw [one_mul])
  have huniv : Set.Iic Real.pi ∪ Set.Ioi Real.pi = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic Real.pi) (Set.Ioi Real.pi) := Set.Iic_disjoint_Ioi le_rfl
  have hsplit : ∫ s : ℝ, g s = (∫ s in Set.Iic Real.pi, g s) + (∫ s in Set.Ioi Real.pi, g s) := by
    rw [← MeasureTheory.setIntegral_univ, ← huniv,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hg_int.integrableOn hg_int.integrableOn]
  have hrefl : ∫ s in Set.Ioi Real.pi, g s = ∫ r in Set.Iic Real.pi, gNeg r := by
    let T : ℝ → ℝ := (fun y => y + 2 * Real.pi) ∘ (fun r => -r)
    have hmp : MeasurePreserving T volume volume :=
      (MeasureTheory.measurePreserving_add_right volume (2 * Real.pi)).comp (Measure.measurePreserving_neg volume)
    have hemb : MeasurableEmbedding T :=
      (measurableEmbedding_addRight (2 * Real.pi)).comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : T ⁻¹' Set.Ioi Real.pi = Set.Iio Real.pi := by
      ext r; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, T, Function.comp_apply]; constructor <;> intro h <;> linarith
    have h1 := hmp.setIntegral_preimage_emb hemb g (Set.Ioi Real.pi)
    rw [hpre] at h1
    rw [← h1, MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic]
    refine setIntegral_congr_fun measurableSet_Iic fun r _ => ?_
    dsimp only [g, gNeg, T, Function.comp_apply]
    have hcos : Real.cos (-r + 2 * Real.pi) = Real.cos r := by
      have h := cos_add_int_mul_two_pi (-r) 1
      simp only [Int.cast_one, mul_one] at h
      rw [h, Real.cos_neg]
    have hsq : (-r + 2 * Real.pi - Real.pi) ^ 2 = (r - Real.pi) ^ 2 := by ring
    have hloc : localGen u (-r + 2 * Real.pi) = localGen u (-r) := by
      have h := localGen_add_int_mul_two_pi u (-r) 1
      simpa only [Int.cast_one, mul_one] using h
    rw [hcos, hsq, hloc]
  rw [hsplit, hrefl, ← MeasureTheory.integral_add hg_int.integrableOn hgNeg_int.integrableOn]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ => by dsimp only [g, gNeg]; ring

/-- Helper: for `0 < σ`, the unwrapped Gaussian-Bessel weight integral is strictly positive
(hence nonzero in `ℂ`). -/
lemma integral_exp_bessel_gauss_ne_zero (x γ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ s : ℝ, (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℂ)) ≠ 0 := by
  have hint : Integrable (fun s : ℝ => Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2)) volume := by
    have h := integrable_bessel_gauss_general 1 x (σ ^ 2) γ (pow_pos hσ 2) zero_lt_one
      (continuous_const (y := (1 : ℂ))) (M := 1) (fun _ => by simp)
    exact h.re.congr (Filter.Eventually.of_forall fun s => by
      dsimp only; rw [one_mul, mul_one]; exact Complex.ofReal_re _)
  have hcont : Continuous (fun s : ℝ => Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2)) :=
    Real.continuous_exp.comp ((continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))
  have hpos : 0 < ∫ s : ℝ, Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hcont hint
      (fun _ => (Real.exp_pos _).le) (Real.exp_pos (x * Real.cos 0 - (σ ^ 2 / 2) * (0 - γ) ^ 2)).ne'
  have heq : (∫ s : ℝ, (Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℂ)) =
      ((∫ s : ℝ, Real.exp (x * Real.cos s - (σ ^ 2 / 2) * (s - γ) ^ 2) : ℝ) : ℂ) :=
    integral_ofReal
  rw [heq]
  exact_mod_cast hpos.ne'

/-- Per-point estimate for `tendsto_bessel_gauss_laplace`. -/
lemma bessel_gauss_laplace_pointwise {S : Set ℝ} (hS_closed : IsClosed S)
    {t0 b0 a0 γ ε δ δ' R η Λx bx ax M : ℝ}
    (ha0 : 0 < a0) (hε : 0 < ε) (hδ'_pos : 0 < δ') (hR_pos : 0 < R)
    (hη_pos : 0 < η) (hη_le1 : η ≤ 1) (hM_nn : 0 ≤ M)
    (hΛ1 : 1 ≤ Λx)
    (hR_tail : |b0| + |b0 * Real.cos t0 - (a0 / 2) * (t0 - γ) ^ 2| + 3 ≤ (a0 / 8) * R ^ 2)
    (hB'_sub_S : Set.Icc (t0 - δ') (t0 + δ') ⊆ S)
    (hB'_phi : ∀ s ∈ Set.Icc (t0 - δ') (t0 + δ'),
      (b0 * Real.cos t0 - (a0 / 2) * (t0 - γ) ^ 2) - η / 2 ≤ b0 * Real.cos s - (a0 / 2) * (s - γ) ^ 2)
    (hB'_in_R : ∀ s ∈ Set.Icc (t0 - δ') (t0 + δ'), |s - γ| ≤ R)
    (hK_gap : ∀ s ∈ (S ∩ Set.Icc (γ - R) (γ + R)) ∩ (Set.Ioo (t0 - δ) (t0 + δ))ᶜ,
      b0 * Real.cos s - (a0 / 2) * (s - γ) ^ 2 ≤ (b0 * Real.cos t0 - (a0 / 2) * (t0 - γ) ^ 2) - 2 * η)
    (hb_close : |bx - b0| ≤ min 1 (η / 4))
    (ha_close : |ax - a0| ≤ min (a0 / 2) (η / (2 * R ^ 2)))
    {H : ℝ → ℂ} (hH_cont : Continuous H) (hH_bd : ∀ s, ‖H s‖ ≤ M)
    (hH_near : ∀ s, |s - t0| ≤ δ → ‖H s - H t0‖ ≤ ε / 2)
    (hexp_lt : (2 * M) * ((2 * R + ∫ s : ℝ, Real.exp (-(a0 / 8) * (s - γ) ^ 2)) / (2 * δ')) *
      Real.exp (-(Λx * (η / 2))) < ε / 2) :
    dist ((∫ s in S, (Real.exp (Λx * (bx * Real.cos s - (ax / 2) * (s - γ) ^ 2)) : ℂ) * H s) /
          (∫ s in S, (Real.exp (Λx * (bx * Real.cos s - (ax / 2) * (s - γ) ^ 2)) : ℂ))) (H t0) < ε := by
  let phi : ℝ → ℝ := fun s => b0 * Real.cos s - (a0 / 2) * (s - γ) ^ 2
  let B : Set ℝ := Set.Ioo (t0 - δ) (t0 + δ)
  let B' : Set ℝ := Set.Icc (t0 - δ') (t0 + δ')
  let K : Set ℝ := (S ∩ Set.Icc (γ - R) (γ + R)) ∩ Bᶜ
  let Tail : Set ℝ := (S \ B) ∩ (Set.Icc (γ - R) (γ + R))ᶜ
  let C_gauss : ℝ := ∫ s : ℝ, Real.exp (-(a0 / 8) * (s - γ) ^ 2)
  have hS_meas : MeasurableSet S := hS_closed.measurableSet
  have hG_int : Integrable (fun s : ℝ => Real.exp (-(a0 / 8) * (s - γ) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < a0 / 8)).comp_sub_right γ
  have hCg_nn : 0 ≤ C_gauss := integral_nonneg fun _ => (Real.exp_pos _).le
  have hΛ_pos : 0 < Λx := lt_of_lt_of_le zero_lt_one hΛ1
  have ha_lo : a0 / 2 ≤ ax := by have h := (abs_le.mp (ha_close.trans (min_le_left _ _))).1; linarith
  have ha_pos : 0 < ax := by linarith
  have hb_abs : |bx| ≤ |b0| + 1 := by
    have h := hb_close.trans (min_le_left _ _)
    calc |bx| = |(bx - b0) + b0| := by ring_nf
      _ ≤ |bx - b0| + |b0| := abs_add_le _ _
      _ ≤ 1 + |b0| := by linarith
      _ = |b0| + 1 := add_comm _ _
  let ψ : ℝ → ℝ := fun s => bx * Real.cos s - (ax / 2) * (s - γ) ^ 2
  let w : ℝ → ℝ := fun s => Real.exp (Λx * ψ s)
  have hw_pos : ∀ s, 0 < w s := fun s => Real.exp_pos _
  have hψ_close : ∀ s, |s - γ| ≤ R → |ψ s - phi s| ≤ η / 2 := by
    intro s hs
    have hdiff : ψ s - phi s = (bx - b0) * Real.cos s - ((ax - a0) / 2) * (s - γ) ^ 2 := by
      dsimp only [ψ, phi]; ring
    rw [hdiff]
    have hsq_le : (s - γ) ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR_pos.le])
    have hb4 : |bx - b0| ≤ η / 4 := hb_close.trans (min_le_right _ _)
    have haR : |ax - a0| ≤ η / (2 * R ^ 2) := ha_close.trans (min_le_right _ _)
    calc |(bx - b0) * Real.cos s - ((ax - a0) / 2) * (s - γ) ^ 2|
        ≤ |(bx - b0) * Real.cos s| + |((ax - a0) / 2) * (s - γ) ^ 2| := abs_sub _ _
      _ = |bx - b0| * |Real.cos s| + (|ax - a0| / 2) * (s - γ) ^ 2 := by
          rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg (s - γ))]
      _ ≤ (η / 4) * 1 + ((η / (2 * R ^ 2)) / 2) * R ^ 2 := by gcongr; exact Real.abs_cos_le_one s
      _ = η / 2 := by field_simp [hR_pos.ne']; ring
  have hw_int : Integrable w volume := by
    have h := integrable_bessel_gauss_general Λx bx ax γ ha_pos hΛ_pos
      (continuous_const (y := (1 : ℂ))) (M := 1) (fun _ => by simp)
    exact h.re.congr (Filter.Eventually.of_forall fun s => by
      dsimp only [w, ψ]; rw [mul_one]; exact Complex.ofReal_re _)
  have hwC_int : Integrable (fun s => (w s : ℂ)) volume := Complex.ofRealCLM.integrable_comp hw_int
  have hwH_int : Integrable (fun s => (w s : ℂ) * H s) volume :=
    integrable_bessel_gauss_general Λx bx ax γ ha_pos hΛ_pos hH_cont hH_bd
  let DenR : ℝ := ∫ s in S, w s
  have hDenR_lb : (2 * δ') * Real.exp (Λx * (phi t0 - η)) ≤ DenR := by
    have h1 : ∫ _ in B', Real.exp (Λx * (phi t0 - η)) ≤ ∫ s in B', w s := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hw_int.integrableOn measurableSet_Icc fun s hs => ?_
      dsimp only [w]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hΛ_pos.le)
      have h1' := hB'_phi s hs
      have h2' := (abs_le.mp (hψ_close s (hB'_in_R s hs))).1
      dsimp only [phi] at h2' ⊢; linarith
    have h2 : ∫ s in B', w s ≤ DenR :=
      setIntegral_mono_set hw_int.integrableOn (Filter.Eventually.of_forall fun s => (hw_pos s).le)
        (Filter.Eventually.of_forall hB'_sub_S)
    have hconst : ∫ _ in B', Real.exp (Λx * (phi t0 - η)) = (2 * δ') * Real.exp (Λx * (phi t0 - η)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  have hDenR_pos : 0 < DenR := lt_of_lt_of_le (by positivity) hDenR_lb
  have hSB_eq : S \ B = K ∪ Tail := by
    ext s; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, K, Tail]; tauto
  have hKT_disj : Disjoint K Tail := by rw [Set.disjoint_left]; intro s h1 h2; exact h2.2 h1.1.2
  have hK_comp : IsCompact K := (isCompact_Icc.inter_left hS_closed).inter_right isOpen_Ioo.isClosed_compl
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hTail_meas : MeasurableSet Tail := (hS_meas.diff isOpen_Ioo.measurableSet).inter measurableSet_Icc.compl
  have hK_ub : ∫ s in K, w s ≤ (2 * R) * Real.exp (Λx * (phi t0 - 3 * η / 2)) := by
    have hle1 : ∫ s in K, w s ≤ ∫ _ in K, Real.exp (Λx * (phi t0 - 3 * η / 2)) := by
      refine setIntegral_mono_on hw_int.integrableOn
        (integrableOn_const hK_comp.measure_lt_top.ne) hK_meas fun s hs => ?_
      dsimp only [w]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hΛ_pos.le)
      have h1' := hK_gap s hs
      have hsR : |s - γ| ≤ R := abs_le.mpr ⟨by linarith [hs.1.2.1], by linarith [hs.1.2.2]⟩
      have h2' := (abs_le.mp (hψ_close s hsR)).2
      dsimp only [phi] at h2' ⊢; linarith
    have hle2 : ∫ _ in K, Real.exp (Λx * (phi t0 - 3 * η / 2)) ≤
        ∫ _ in Set.Icc (γ - R) (γ + R), Real.exp (Λx * (phi t0 - 3 * η / 2)) :=
      setIntegral_mono_set (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ hs => hs.1.2)
    have hconst : ∫ _ in Set.Icc (γ - R) (γ + R), Real.exp (Λx * (phi t0 - 3 * η / 2)) =
        (2 * R) * Real.exp (Λx * (phi t0 - 3 * η / 2)) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  have hTail_ub : ∫ s in Tail, w s ≤ C_gauss * Real.exp (Λx * (phi t0 - 3 * η / 2)) := by
    have hpt : ∀ s ∈ Tail, w s ≤ Real.exp (Λx * (phi t0 - 3 * η / 2)) * Real.exp (-(a0 / 8) * (s - γ) ^ 2) := by
      intro s hs
      have hgt : R < |s - γ| := by
        by_contra hle; push Not at hle
        exact hs.2 ⟨by linarith [(abs_le.mp hle).1], by linarith [(abs_le.mp hle).2]⟩
      have hsq_ge : R ^ 2 ≤ (s - γ) ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hR_pos.le]; exact hgt.le)
      have hψ_tail : ψ s ≤ phi t0 - 3 * η / 2 - (a0 / 8) * (s - γ) ^ 2 := by
        dsimp only [ψ]
        have hcos_ub : bx * Real.cos s ≤ |b0| + 1 := by
          calc bx * Real.cos s ≤ |bx * Real.cos s| := le_abs_self _
            _ = |bx| * |Real.cos s| := abs_mul _ _
            _ ≤ (|b0| + 1) * 1 := mul_le_mul hb_abs (Real.abs_cos_le_one s) (abs_nonneg _) (by positivity)
            _ = |b0| + 1 := mul_one _
        have hquad : (a0 / 4) * (s - γ) ^ 2 ≤ (ax / 2) * (s - γ) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        have hR2 : |b0| + |phi t0| + 3 ≤ (a0 / 8) * (s - γ) ^ 2 :=
          hR_tail.trans (mul_le_mul_of_nonneg_left hsq_ge (by positivity))
        have hphi_abs : -|phi t0| ≤ phi t0 := neg_abs_le _
        linarith
      rw [← Real.exp_add]; dsimp only [w]
      refine Real.exp_le_exp.mpr ?_
      have h1 : Λx * ψ s ≤ Λx * (phi t0 - 3 * η / 2) - Λx * ((a0 / 8) * (s - γ) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hψ_tail hΛ_pos.le; linarith
      have h2 : (a0 / 8) * (s - γ) ^ 2 ≤ Λx * ((a0 / 8) * (s - γ) ^ 2) :=
        le_mul_of_one_le_left (by positivity) hΛ1
      linarith
    have h1 : ∫ s in Tail, w s ≤ ∫ s in Tail,
        Real.exp (Λx * (phi t0 - 3 * η / 2)) * Real.exp (-(a0 / 8) * (s - γ) ^ 2) :=
      setIntegral_mono_on hw_int.integrableOn (hG_int.const_mul _).integrableOn hTail_meas hpt
    have h2 : ∫ s in Tail, Real.exp (Λx * (phi t0 - 3 * η / 2)) * Real.exp (-(a0 / 8) * (s - γ) ^ 2) ≤
        Real.exp (Λx * (phi t0 - 3 * η / 2)) * C_gauss := by
      have hle := setIntegral_mono_set (s := Tail) (t := Set.univ) hG_int.integrableOn
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall fun _ _ => Set.mem_univ _)
      rw [MeasureTheory.setIntegral_univ] at hle
      rw [MeasureTheory.integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    have hcomm : Real.exp (Λx * (phi t0 - 3 * η / 2)) * C_gauss =
        C_gauss * Real.exp (Λx * (phi t0 - 3 * η / 2)) := mul_comm _ _
    linarith
  have hSB_ub : ∫ s in S \ B, w s ≤ (2 * R + C_gauss) * Real.exp (Λx * (phi t0 - 3 * η / 2)) := by
    rw [hSB_eq, MeasureTheory.setIntegral_union hKT_disj hTail_meas hw_int.integrableOn hw_int.integrableOn]
    linarith
  have hDenC_eq : (∫ s in S, (w s : ℂ)) = (DenR : ℂ) := by dsimp only [DenR]; exact integral_ofReal
  have hDenC_ne : (∫ s in S, (w s : ℂ)) ≠ 0 := by rw [hDenC_eq]; exact_mod_cast hDenR_pos.ne'
  rw [dist_eq_norm, div_sub' hDenC_ne, norm_div, hDenC_eq, Complex.norm_real, Real.norm_of_nonneg hDenR_pos.le]
  have hnum_sub : (∫ s in S, (w s : ℂ) * H s) - (DenR : ℂ) * H t0 =
      ∫ s in S, (w s : ℂ) * (H s - H t0) := by
    rw [← hDenC_eq, ← MeasureTheory.integral_mul_const,
      ← MeasureTheory.integral_sub hwH_int.integrableOn (hwC_int.mul_const (H t0)).integrableOn]
    refine setIntegral_congr_fun hS_meas fun s _ => by ring
  have hdiff_int : Integrable (fun s => (w s : ℂ) * (H s - H t0)) volume :=
    (hwH_int.sub (hwC_int.mul_const (H t0))).congr (Filter.Eventually.of_forall fun s => by
      dsimp only [Pi.sub_apply]; ring)
  have hS_split : S = (S ∩ B) ∪ (S \ B) := by ext s; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hSB_disj : Disjoint (S ∩ B) (S \ B) := by rw [Set.disjoint_left]; intro s h1 h2; exact h2.2 h1.2
  have hS_int_split : (∫ s in S, (w s : ℂ) * (H s - H t0)) =
      (∫ s in S ∩ B, (w s : ℂ) * (H s - H t0)) + (∫ s in S \ B, (w s : ℂ) * (H s - H t0)) := by
    conv_lhs => rw [hS_split]
    exact MeasureTheory.setIntegral_union hSB_disj (hS_meas.diff isOpen_Ioo.measurableSet)
      hdiff_int.integrableOn hdiff_int.integrableOn
  have hnear_bd : ‖∫ s in S ∩ B, (w s : ℂ) * (H s - H t0)‖ ≤ (ε / 2) * DenR := by
    calc ‖∫ s in S ∩ B, (w s : ℂ) * (H s - H t0)‖
        ≤ ∫ s in S ∩ B, ‖(w s : ℂ) * (H s - H t0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in S ∩ B, (ε / 2) * w s := by
          refine setIntegral_mono_on hdiff_int.norm.integrableOn (hw_int.const_mul _).integrableOn
            (hS_meas.inter isOpen_Ioo.measurableSet) fun s hs => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos s).le, mul_comm]
          exact mul_le_mul_of_nonneg_right (hH_near s (abs_le.mpr ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩))
            (hw_pos s).le
      _ ≤ ∫ s in S, (ε / 2) * w s :=
          setIntegral_mono_set (hw_int.const_mul _).integrableOn
            (Filter.Eventually.of_forall fun s => mul_nonneg (by linarith) (hw_pos s).le)
            (Filter.Eventually.of_forall fun _ h => h.1)
      _ = (ε / 2) * DenR := MeasureTheory.integral_const_mul _ _
  have hfar_bd : ‖∫ s in S \ B, (w s : ℂ) * (H s - H t0)‖ ≤ (2 * M) * ∫ s in S \ B, w s := by
    calc ‖∫ s in S \ B, (w s : ℂ) * (H s - H t0)‖
        ≤ ∫ s in S \ B, ‖(w s : ℂ) * (H s - H t0)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in S \ B, (2 * M) * w s := by
          refine setIntegral_mono_on hdiff_int.norm.integrableOn (hw_int.const_mul _).integrableOn
            (hS_meas.diff isOpen_Ioo.measurableSet) fun s _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos s).le, mul_comm]
          exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hH_bd s, hH_bd t0])) (hw_pos s).le
      _ = (2 * M) * ∫ s in S \ B, w s := MeasureTheory.integral_const_mul _ _
  have hrat_ub : ((2 * M) * ∫ s in S \ B, w s) / DenR ≤
      (2 * M) * ((2 * R + C_gauss) / (2 * δ')) * Real.exp (-(Λx * (η / 2))) := by
    have hnum_le : (2 * M) * ∫ s in S \ B, w s ≤
        (2 * M) * ((2 * R + C_gauss) * Real.exp (Λx * (phi t0 - 3 * η / 2))) :=
      mul_le_mul_of_nonneg_left hSB_ub (by linarith)
    calc ((2 * M) * ∫ s in S \ B, w s) / DenR
        ≤ ((2 * M) * ((2 * R + C_gauss) * Real.exp (Λx * (phi t0 - 3 * η / 2)))) /
            ((2 * δ') * Real.exp (Λx * (phi t0 - η))) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hDenR_lb
      _ = (2 * M) * ((2 * R + C_gauss) / (2 * δ')) * Real.exp (-(Λx * (η / 2))) := by
          rw [show Λx * (phi t0 - 3 * η / 2) = Λx * (phi t0 - η) + -(Λx * (η / 2)) by ring, Real.exp_add]
          have hene : Real.exp (Λx * (phi t0 - η)) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hδ'_pos.ne', hene]
  rw [hnum_sub, hS_int_split]
  have htri := norm_add_le (∫ s in S ∩ B, (w s : ℂ) * (H s - H t0)) (∫ s in S \ B, (w s : ℂ) * (H s - H t0))
  have hdiv_le : ‖(∫ s in S ∩ B, (w s : ℂ) * (H s - H t0)) + (∫ s in S \ B, (w s : ℂ) * (H s - H t0))‖ / DenR ≤
      ((ε / 2) * DenR + (2 * M) * ∫ s in S \ B, w s) / DenR :=
    div_le_div_of_nonneg_right (htri.trans (add_le_add hnear_bd hfar_bd)) hDenR_pos.le
  rw [add_div, mul_div_cancel_right₀ _ hDenR_pos.ne'] at hdiv_le
  linarith

/-- **Universal Laplace measure-concentration lemma (no Hessian/nondegeneracy hypothesis needed):**
for a closed set `S ⊆ ℝ`, a strict global maximizer `t0` of `φ(s) = b0 cos s - (a0 / 2)(s - γ)²`
on `S` lying in the interior of `S` (`∃ ρ > 0, [t0 - ρ, t0 + ρ] ⊆ S`), `a0 > 0`, `Λ x → +∞`,
`b x → b0`, `a x → a0`, and bounded continuous `H : ℝ → ℂ`:
`(∫ s in S, exp(Λ x (b x cos s - (a x / 2)(s - γ)²)) H s) / (∫ s in S, exp(...)) → H t0`. -/
theorem tendsto_bessel_gauss_laplace {S : Set ℝ} (hS_closed : IsClosed S) {t0 b0 a0 γ : ℝ}
    (ha0 : 0 < a0) (hball : ∃ ρ > 0, Set.Icc (t0 - ρ) (t0 + ρ) ⊆ S)
    (hmax : ∀ s ∈ S, s ≠ t0 →
      b0 * Real.cos s - (a0 / 2) * (s - γ) ^ 2 < b0 * Real.cos t0 - (a0 / 2) * (t0 - γ) ^ 2)
    {Λ b a : ℝ → ℝ} (hΛ : Tendsto Λ atTop atTop) (hb : Tendsto b atTop (𝓝 b0))
    (ha : Tendsto a atTop (𝓝 a0)) {H : ℝ → ℂ} (hH_cont : Continuous H)
    {M : ℝ} (hM_nn : 0 ≤ M) (hH_bd : ∀ s, ‖H s‖ ≤ M) :
    Tendsto (fun x : ℝ =>
      (∫ s in S, (Real.exp (Λ x * (b x * Real.cos s - (a x / 2) * (s - γ) ^ 2)) : ℂ) * H s) /
      (∫ s in S, (Real.exp (Λ x * (b x * Real.cos s - (a x / 2) * (s - γ) ^ 2)) : ℂ)))
      atTop (𝓝 (H t0)) := by
  let phi : ℝ → ℝ := fun s => b0 * Real.cos s - (a0 / 2) * (s - γ) ^ 2
  have hphi_cont : Continuous phi :=
    (continuous_const.mul Real.continuous_cos).sub
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hρ_sub⟩ := hball
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := t0)) (ε / 2) (by linarith)
  let δ : ℝ := min ρ (δ1 / 2)
  have hδ_pos : 0 < δ := lt_min hρ (by linarith)
  have hδ_sub : Set.Icc (t0 - δ) (t0 + δ) ⊆ S :=
    (Set.Icc_subset_Icc (by linarith [min_le_left ρ (δ1 / 2)]) (by linarith [min_le_left ρ (δ1 / 2)])).trans hρ_sub
  have hH_near : ∀ s, |s - t0| ≤ δ → ‖H s - H t0‖ ≤ ε / 2 := by
    intro s hs
    have hlt : dist s t0 < δ1 := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hs (lt_of_le_of_lt (min_le_right ρ (δ1 / 2)) (by linarith))
    rw [← dist_eq_norm]; exact (hδ1 hlt).le
  let R : ℝ := max (|t0 - γ| + δ + 1) (Real.sqrt (8 * (|b0| + |phi t0| + 3) / a0) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hR_ball : |t0 - γ| + δ + 1 ≤ R := le_max_left _ _
  have hR_tail : |b0| + |phi t0| + 3 ≤ (a0 / 8) * R ^ 2 := by
    have h1 : Real.sqrt (8 * (|b0| + |phi t0| + 3) / a0) ≤ R :=
      (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hsq : 8 * (|b0| + |phi t0| + 3) / a0 ≤ R ^ 2 := by
      have hnn : 0 ≤ 8 * (|b0| + |phi t0| + 3) / a0 := by positivity
      calc 8 * (|b0| + |phi t0| + 3) / a0
          = (Real.sqrt (8 * (|b0| + |phi t0| + 3) / a0)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hR_pos.le]; exact h1)
    rw [div_le_iff₀ ha0] at hsq; linarith
  let B : Set ℝ := Set.Ioo (t0 - δ) (t0 + δ)
  let K : Set ℝ := (S ∩ Set.Icc (γ - R) (γ + R)) ∩ Bᶜ
  have hK_comp : IsCompact K := (isCompact_Icc.inter_left hS_closed).inter_right isOpen_Ioo.isClosed_compl
  have heta : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ K, phi s ≤ phi t0 - 2 * η := by
    by_cases hKne : K.Nonempty
    · obtain ⟨s1, hs1_mem, hs1_max⟩ := hK_comp.exists_isMaxOn hKne hphi_cont.continuousOn
      have hs1_ne : s1 ≠ t0 := by intro heq; subst heq; exact hs1_mem.2 (by simp [B, hδ_pos])
      have hlt : phi s1 < phi t0 := hmax s1 hs1_mem.1.1 hs1_ne
      refine ⟨min 1 ((phi t0 - phi s1) / 2), lt_min zero_lt_one (by linarith), min_le_left _ _, fun s hs => ?_⟩
      have h1 : phi s ≤ phi s1 := hs1_max hs
      have h2 : 2 * min 1 ((phi t0 - phi s1) / 2) ≤ phi t0 - phi s1 := by
        have := min_le_right 1 ((phi t0 - phi s1) / 2); linarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, le_rfl, fun s hs => by rw [hKne] at hs; exact hs.elim⟩
  obtain ⟨η, hη_pos, hη_le1, hK_gap⟩ := heta
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp (hphi_cont.continuousAt (x := t0)) (η / 2) (by linarith)
  let δ' : ℝ := min δ (δ2 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  let B' : Set ℝ := Set.Icc (t0 - δ') (t0 + δ')
  have hB'_sub_S : B' ⊆ S := (Set.Icc_subset_Icc (by linarith) (by linarith)).trans hδ_sub
  have hB'_phi : ∀ s ∈ B', phi t0 - η / 2 ≤ phi s := by
    intro s hs
    have hdist : dist s t0 < δ2 := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hlt := hδ2 hdist
    rw [Real.dist_eq] at hlt
    linarith [(abs_le.mp hlt.le).1]
  have hB'_in_R : ∀ s ∈ B', |s - γ| ≤ R := by
    intro s hs
    have habs : |s - t0| ≤ δ := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    calc |s - γ| = |(s - t0) + (t0 - γ)| := by ring_nf
      _ ≤ |s - t0| + |t0 - γ| := abs_add_le _ _
      _ ≤ δ + |t0 - γ| := by linarith
      _ ≤ R := by linarith [hR_ball]
  let C_gauss : ℝ := ∫ s : ℝ, Real.exp (-(a0 / 8) * (s - γ) ^ 2)
  have hCg_nn : 0 ≤ C_gauss := integral_nonneg fun _ => (Real.exp_pos _).le
  let K_rat : ℝ := (2 * M) * ((2 * R + C_gauss) / (2 * δ'))
  have hev_Λ1 : ∀ᶠ x in atTop, 1 ≤ Λ x := hΛ.eventually_ge_atTop 1
  have hev_exp : ∀ᶠ x in atTop, K_rat * Real.exp (-(Λ x * (η / 2))) < ε / 2 := by
    have hto0 : Tendsto (fun x : ℝ => K_rat * Real.exp (-(Λ x * (η / 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Λ x * (η / 2)) atTop atTop := hΛ.atTop_mul_const (by linarith)
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K_rat
    exact hto0.eventually (Iio_mem_nhds (by linarith))
  have hev_b : ∀ᶠ x in atTop, |b x - b0| ≤ min 1 (η / 4) := by
    have hm : 0 < min 1 (η / 4) := lt_min zero_lt_one (by linarith)
    exact (Metric.tendsto_nhds.mp hb _ hm).mono fun x hx => by rw [Real.dist_eq] at hx; exact hx.le
  have hev_a : ∀ᶠ x in atTop, |a x - a0| ≤ min (a0 / 2) (η / (2 * R ^ 2)) := by
    have hm : 0 < min (a0 / 2) (η / (2 * R ^ 2)) := lt_min (by linarith) (by positivity)
    exact (Metric.tendsto_nhds.mp ha _ hm).mono fun x hx => by rw [Real.dist_eq] at hx; exact hx.le
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hev_Λ1.and (hev_exp.and (hev_b.and hev_a)))
  refine ⟨X0, fun x hx => ?_⟩
  obtain ⟨hΛ1, hexp_lt, hb_close, ha_close⟩ := hX0 x hx
  exact bessel_gauss_laplace_pointwise hS_closed ha0 hε hδ'_pos hR_pos hη_pos hη_le1 hM_nn
    hΛ1 hR_tail hB'_sub_S hB'_phi hB'_in_R hK_gap hb_close ha_close hH_cont hH_bd hH_near hexp_lt

/-- Variational exponent `φ(α, γ, t) = cos t - (α / 2) (t - γ)²` for Model 2 Gaussian scaling. -/
def phiBessel (α γ t : ℝ) : ℝ :=
  Real.cos t - (α / 2) * (t - γ) ^ 2

/-- Derivative of `phiBessel α γ`. -/
lemma hasDerivAt_phiBessel (α γ t : ℝ) :
    HasDerivAt (phiBessel α γ) (-(Real.sin t) - α * (t - γ)) t := by
  unfold phiBessel
  have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have h2 : HasDerivAt (fun s : ℝ => (α / 2) * (s - γ) ^ 2) (α * (t - γ)) t := by
    have hsub : HasDerivAt (fun s : ℝ => s - γ) 1 t := (hasDerivAt_id t).sub_const γ
    have hpow := hsub.pow 2
    have hmul := hpow.const_mul (α / 2)
    convert hmul using 1; ring
  exact h1.sub h2

/-- Strict inequality `|sin y| < |y|` for every `y ≠ 0`. -/
lemma abs_sin_lt_abs_of_ne_zero {y : ℝ} (hy : y ≠ 0) : |Real.sin y| < |y| := by
  have hpos : 0 < |y| := abs_pos.mpr hy
  rcases lt_or_gt_of_ne hy with hneg | hgt
  · rw [abs_of_neg hneg]
    have h1 : Real.sin (-y) < -y := Real.sin_lt (by linarith)
    rw [Real.sin_neg] at h1
    have h2 : Real.sin y < -y := by
      by_cases hle : -y ≤ 1
      · have hpos' : 0 < Real.sin (-y) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
        rw [Real.sin_neg] at hpos'; linarith
      · linarith [Real.sin_le_one y]
    exact abs_lt.mpr ⟨by linarith, h2⟩
  · rw [abs_of_pos hgt]
    have h1 : Real.sin y < y := Real.sin_lt hgt
    have h2 : -y < Real.sin y := by
      by_cases hle : y ≤ 1
      · have hpos' : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith [Real.pi_gt_three])
        linarith
      · linarith [Real.neg_one_le_sin y]
    exact abs_lt.mpr ⟨h2, h1⟩

/-- Helper: for `0 < α`, `γ < π`, and `π < t`, `s := |wrap t| ∈ [0, π]` strictly beats `t`
in `phiBessel α γ`. -/
lemma phiBessel_lt_abs_wrap_of_gt_pi {α γ t : ℝ} (hα : 0 < α) (hγpi : γ < Real.pi)
    (ht : Real.pi < t) :
    phiBessel α γ t < phiBessel α γ |wrap t| := by
  unfold phiBessel
  obtain ⟨k, hk⟩ := wrap_sub_eq_int_mul t
  have hcos_eq : Real.cos |wrap t| = Real.cos t := by
    have h1 : t = wrap t + 2 * Real.pi * (k : ℝ) := by linarith
    conv_rhs => rw [h1]
    rw [cos_add_int_mul_two_pi, Real.cos_abs]
  rw [hcos_eq]
  have hs_le : |wrap t| ≤ Real.pi := abs_le.mpr ⟨(wrap_gt_neg_pi t).le, wrap_le_pi t⟩
  have hsum_gt : 2 * γ < |wrap t| + t := by
    by_cases h2pi : 2 * Real.pi ≤ t
    · linarith [abs_nonneg (wrap t)]
    · push Not at h2pi
      have hw : wrap t = t - 2 * Real.pi := by
        have h1 : wrap (t - 2 * Real.pi) = t - 2 * Real.pi :=
          wrap_of_mem (by linarith) (by linarith)
        have h2 : t = (t - 2 * Real.pi) + 2 * Real.pi * ((1 : ℤ) : ℝ) := by push_cast; ring
        conv_lhs => rw [h2]
        rw [wrap_add_int_mul, h1]
      rw [hw, abs_of_neg (by linarith)]
      linarith
  have hsq : (|wrap t| - γ) ^ 2 < (t - γ) ^ 2 := by
    have hdiff : (t - γ) ^ 2 - (|wrap t| - γ) ^ 2 = (t - |wrap t|) * (|wrap t| + t - 2 * γ) := by ring
    have hpos : 0 < (t - |wrap t|) * (|wrap t| + t - 2 * γ) := mul_pos (by linarith) (by linarith)
    linarith
  nlinarith

/-- **Part (4) Model 2 — Non-cut unique saddle (`0 < α`, `-π < γ < π`):**
there exists a unique `t_* ∈ (-π, π)` solving `Real.sin t_* = α * (γ - t_*)`, and `t_*` is the
unique strict global maximizer of `phiBessel α γ` on all of `ℝ`. -/
theorem existsUnique_besselSaddle_noncut {α γ : ℝ} (hα : 0 < α)
    (hlo : -Real.pi < γ) (hhi : γ < Real.pi) :
    ∃! tStar : ℝ, tStar ∈ Set.Ioo (-Real.pi) Real.pi ∧
      Real.sin tStar = α * (γ - tStar) ∧
      (∀ t' ∈ Set.Ioo (-Real.pi) Real.pi, Real.sin t' = α * (γ - t') → t' = tStar) ∧
      ∀ s : ℝ, s ≠ tStar → phiBessel α γ s < phiBessel α γ tStar := by
  -- First prove the positive case `0 < γ < π`
  have hpos_case : ∀ {g0 : ℝ}, 0 < g0 → g0 < Real.pi →
      ∃ tStar ∈ Set.Ioo 0 g0, Real.sin tStar = α * (g0 - tStar) ∧
        (∀ t' ∈ Set.Ioo (-Real.pi) Real.pi, Real.sin t' = α * (g0 - t') → t' = tStar) ∧
        ∀ s : ℝ, s ≠ tStar → phiBessel α g0 s < phiBessel α g0 tStar := by
    intro g0 hg0 hgpi
    let g : ℝ → ℝ := fun t => α * (g0 - t) - Real.sin t
    have hg_cont : Continuous g :=
      (continuous_const.mul (continuous_const.sub continuous_id)).sub Real.continuous_sin
    have hg_deriv : ∀ t, HasDerivAt g (-α - Real.cos t) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => α * (g0 - s)) (α * (0 - 1)) t :=
        ((hasDerivAt_const t g0).fun_sub (hasDerivAt_id' t)).const_mul α
      have h1' : HasDerivAt (fun s : ℝ => α * (g0 - s)) (-α) t := by
        rwa [show α * (0 - 1) = -α by ring] at h1
      exact h1'.sub (Real.hasDerivAt_sin t)
    have hg_0 : 0 < g 0 := by dsimp only [g]; rw [Real.sin_zero]; nlinarith
    have hg_g0 : g g0 < 0 := by
      dsimp only [g]; rw [sub_self, mul_zero, zero_sub]
      linarith [Real.sin_pos_of_pos_of_lt_pi hg0 hgpi]
    -- Find `b ∈ (0, g0]` such that `g` is `StrictAntiOn [0, b]`, `g b < 0`, and `∀ t ∈ [b, g0], g t < 0`
    have hb_exists : ∃ b : ℝ, 0 < b ∧ b ≤ g0 ∧ StrictAntiOn g (Set.Icc 0 b) ∧
        ∀ t ∈ Set.Icc b g0, g t < 0 := by
      by_cases hα1 : 1 ≤ α
      · refine ⟨g0, hg0, le_rfl, ?_, fun t ht => by
          have : t = g0 := le_antisymm ht.2 ht.1
          rw [this]; exact hg_g0⟩
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 g0) hg_cont.continuousOn fun t ht => ?_
        rw [interior_Icc] at ht
        rw [(hg_deriv t).deriv]
        have hcos : -1 < Real.cos t := by
          have h := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le |> fun _ => ⟨ht.1.le, ht.2.le.trans hgpi.le⟩)
            (Set.right_mem_Icc.mpr Real.pi_pos.le) (ht.2.trans hgpi)
          rw [Real.cos_pi] at h; exact h
        linarith
      · push Not at hα1
        let tc : ℝ := Real.arccos (-α)
        have htc_pos : 0 < tc := Real.arccos_pos.mpr (by linarith)
        have htc_lt_pi : tc < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
        have hcos_tc : Real.cos tc = -α := Real.cos_arccos (by linarith) (by linarith)
        let b : ℝ := min tc g0
        have hb_pos : 0 < b := lt_min htc_pos hg0
        have hb_le_g0 : b ≤ g0 := min_le_right _ _
        have hb_le_tc : b ≤ tc := min_le_left _ _
        have hanti : StrictAntiOn g (Set.Icc 0 b) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) hg_cont.continuousOn fun t ht => ?_
          rw [interior_Icc] at ht
          rw [(hg_deriv t).deriv]
          have hcos : -α < Real.cos t := by
            rw [← hcos_tc]
            exact Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le.trans (hb_le_g0.trans hgpi.le)⟩
              ⟨htc_pos.le, htc_lt_pi.le⟩ (lt_of_lt_of_le ht.2 hb_le_tc)
          linarith
        have hneg_right : ∀ t ∈ Set.Icc b g0, g t < 0 := by
          by_cases hcg : tc < g0
          · have hb_eq : b = tc := min_eq_left hcg.le
            have hmono : StrictMonoOn g (Set.Icc tc g0) := by
              refine strictMonoOn_of_deriv_pos (convex_Icc tc g0) hg_cont.continuousOn fun t ht => ?_
              rw [interior_Icc] at ht
              rw [(hg_deriv t).deriv]
              have hcos : Real.cos t < -α := by
                rw [← hcos_tc]
                exact Real.strictAntiOn_cos ⟨htc_pos.le, htc_lt_pi.le⟩
                  ⟨ht.1.le.trans' htc_pos.le, ht.2.le.trans hgpi.le⟩ ht.1
              linarith
            intro t ht; rw [hb_eq] at ht
            rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact hg_g0
            · exact (hmono ⟨ht.1, ht.2⟩ ⟨hcg.le, le_rfl⟩ hlt).trans hg_g0
          · push Not at hcg
            have hb_eq : b = g0 := min_eq_right hcg
            intro t ht; rw [hb_eq] at ht
            have : t = g0 := le_antisymm ht.2 ht.1
            rw [this]; exact hg_g0
        exact ⟨b, hb_pos, hb_le_g0, hanti, hneg_right⟩
    obtain ⟨b, hb_pos, hb_le_g0, hg_anti, hg_neg_right⟩ := hb_exists
    have hgb_neg : g b < 0 := hg_neg_right b ⟨le_rfl, hb_le_g0⟩
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g b) (g 0) := ⟨hgb_neg.le, hg_0.le⟩
    obtain ⟨tStar, htStar_mem, htStar_zero⟩ := intermediate_value_Icc' hb_pos.le hg_cont.continuousOn h0_mem
    have htStar_pos : 0 < tStar := by
      rcases eq_or_lt_of_le htStar_mem.1 with heq | hlt
      · subst heq; linarith
      · exact hlt
    have htStar_lt_b : tStar < b := by
      rcases eq_or_lt_of_le htStar_mem.2 with heq | hlt
      · subst heq; linarith
      · exact hlt
    have htStar_lt_g0 : tStar < g0 := lt_of_lt_of_le htStar_lt_b hb_le_g0
    have hsin_eq : Real.sin tStar = α * (g0 - tStar) := by dsimp only [g] at htStar_zero; linarith
    -- `phiBessel α g0` is `StrictMonoOn [0, tStar]` and `StrictAntiOn [tStar, π]`!
    have hphi_cont : Continuous (phiBessel α g0) :=
      Real.continuous_cos.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
    have hphi_mono : StrictMonoOn (phiBessel α g0) (Set.Icc 0 tStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 tStar) hphi_cont.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_phiBessel α g0 t).deriv]
      have hgt : g tStar < g t := hg_anti ⟨ht.1.le, ht.2.le.trans htStar_lt_b.le⟩ htStar_mem ht.2
      dsimp only [g] at hgt htStar_zero; linarith
    have hphi_anti : StrictAntiOn (phiBessel α g0) (Set.Icc tStar Real.pi) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc tStar Real.pi) hphi_cont.continuousOn fun t ht => ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_phiBessel α g0 t).deriv]
      by_cases htb : t ≤ b
      · have hlt : g t < g tStar := hg_anti htStar_mem ⟨htStar_pos.le.trans ht.1.le, htb⟩ ht.1
        dsimp only [g] at hlt htStar_zero; linarith
      · push Not at htb
        by_cases htg : t ≤ g0
        · have hneg := hg_neg_right t ⟨htb.le, htg⟩
          dsimp only [g] at hneg; linarith
        · push Not at htg
          have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi (htStar_pos.trans ht.1) ht.2
          nlinarith
    have hmax_0pi : ∀ s ∈ Set.Icc 0 Real.pi, s ≠ tStar → phiBessel α g0 s < phiBessel α g0 tStar := by
      intro s hs hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hphi_mono ⟨hs.1, hlt.le⟩ ⟨htStar_pos.le, le_rfl⟩ hlt
      · exact hphi_anti ⟨le_rfl, htStar_lt_g0.le.trans hgpi.le⟩ ⟨hgt.le, hs.2⟩ hgt
    have huniq_root_pos : ∀ t' ∈ Set.Ioo (-Real.pi) Real.pi, Real.sin t' = α * (g0 - t') → t' = tStar := by
      intro t' ht'_mem ht'_sin
      by_cases ht'0 : t' ≤ 0
      · rcases eq_or_lt_of_le ht'0 with rfl | hneg
        · rw [Real.sin_zero] at ht'_sin; nlinarith
        · have hsin_neg : Real.sin t' < 0 := by
            have hp : 0 < Real.sin (-t') := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht'_mem.1])
            rw [Real.sin_neg] at hp; linarith
          nlinarith
      · push Not at ht'0
        by_cases htb : t' ≤ b
        · exact hg_anti.injOn ⟨ht'0.le, htb⟩ htStar_mem (by dsimp only [g]; linarith [hsin_eq, ht'_sin])
        · push Not at htb
          by_cases htg : t' ≤ g0
          · have hneg := hg_neg_right t' ⟨htb.le, htg⟩
            dsimp only [g] at hneg; linarith
          · push Not at htg
            have hsin_pos : 0 < Real.sin t' := Real.sin_pos_of_pos_of_lt_pi ht'0 ht'_mem.2
            nlinarith
    refine ⟨tStar, ⟨htStar_pos, htStar_lt_g0⟩, hsin_eq, huniq_root_pos, fun s hs_ne => ?_⟩
    by_cases hs0 : s < 0
    · have hneg_lt : phiBessel α g0 s < phiBessel α g0 (-s) := by
        unfold phiBessel; rw [Real.cos_neg]
        have : (-s - g0) ^ 2 < (s - g0) ^ 2 := by nlinarith
        nlinarith
      by_cases hns : -s ≤ Real.pi
      · by_cases heq : -s = tStar
        · rwa [heq] at hneg_lt
        · exact hneg_lt.trans (hmax_0pi (-s) ⟨by linarith, hns⟩ heq)
      · push Not at hns
        have hw_lt := phiBessel_lt_abs_wrap_of_gt_pi hα hgpi hns
        have hw_mem : |wrap (-s)| ∈ Set.Icc 0 Real.pi :=
          ⟨abs_nonneg _, abs_le.mpr ⟨(wrap_gt_neg_pi _).le, wrap_le_pi _⟩⟩
        by_cases heq : |wrap (-s)| = tStar
        · rw [heq] at hw_lt; exact hneg_lt.trans hw_lt
        · exact (hneg_lt.trans hw_lt).trans (hmax_0pi _ hw_mem heq)
    · push Not at hs0
      by_cases hspi : s ≤ Real.pi
      · exact hmax_0pi s ⟨hs0, hspi⟩ hs_ne
      · push Not at hspi
        have hw_lt := phiBessel_lt_abs_wrap_of_gt_pi hα hgpi hspi
        have hw_mem : |wrap s| ∈ Set.Icc 0 Real.pi :=
          ⟨abs_nonneg _, abs_le.mpr ⟨(wrap_gt_neg_pi _).le, wrap_le_pi _⟩⟩
        by_cases heq : |wrap s| = tStar
        · rwa [heq] at hw_lt
        · exact hw_lt.trans (hmax_0pi _ hw_mem heq)
  -- Dispatch by sign of `γ` (`γ = 0`, `γ > 0`, `γ < 0`)
  suffices hex : ∃ tStar ∈ Set.Ioo (-Real.pi) Real.pi, Real.sin tStar = α * (γ - tStar) ∧
      (∀ t' ∈ Set.Ioo (-Real.pi) Real.pi, Real.sin t' = α * (γ - t') → t' = tStar) ∧
      ∀ s : ℝ, s ≠ tStar → phiBessel α γ s < phiBessel α γ tStar by
    obtain ⟨tStar, hmem, hsin, huniq, hmax⟩ := hex
    exact ⟨tStar, ⟨hmem, hsin, huniq, hmax⟩, fun t' ⟨hm', hs', _, _⟩ => huniq t' hm' hs'⟩
  rcases lt_trichotomy γ 0 with hneg | rfl | hpos
  · obtain ⟨t0, ht0_mem, ht0_sin, ht0_uniq, ht0_max⟩ :=
      hpos_case (by linarith : 0 < -γ) (by linarith : -γ < Real.pi)
    refine ⟨-t0, ⟨by linarith [ht0_mem.2], by linarith [ht0_mem.1]⟩, ?_, ?_, fun s hs_ne => ?_⟩
    · rw [Real.sin_neg, ht0_sin]; ring
    · intro t' ht'_mem ht'_sin
      have hnt : -t' = t0 := ht0_uniq (-t') ⟨by linarith [ht'_mem.2], by linarith [ht'_mem.1]⟩
        (by rw [Real.sin_neg, ht'_sin]; ring)
      linarith
    · have hsym : ∀ u, phiBessel α γ u = phiBessel α (-γ) (-u) := fun u => by
        unfold phiBessel; rw [Real.cos_neg]; ring
      rw [hsym s, hsym (-t0), neg_neg]
      exact ht0_max (-s) (by intro heq; apply hs_ne; linarith)
  · refine ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, by simp, ?_, fun s hs_ne => ?_⟩
    · intro t' ht'_mem ht'_sin
      rcases lt_trichotomy t' 0 with hlt | rfl | hgt
      · have hp : 0 < Real.sin (-t') := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht'_mem.1])
        rw [Real.sin_neg] at hp; nlinarith
      · rfl
      · have hp : 0 < Real.sin t' := Real.sin_pos_of_pos_of_lt_pi hgt ht'_mem.2
        nlinarith
    · unfold phiBessel; simp only [sub_zero, Real.cos_zero, sq, mul_zero]
      have hsq : 0 < s * s := mul_self_pos.mpr hs_ne
      nlinarith [Real.cos_le_one s]
  · obtain ⟨t0, ht0_mem, ht0_sin, ht0_uniq, ht0_max⟩ := hpos_case hpos hhi
    exact ⟨t0, ⟨by linarith [Real.pi_pos, ht0_mem.1], ht0_mem.2.trans hhi⟩, ht0_sin, ht0_uniq, ht0_max⟩

/-- **Part (4) Model 2 — Branch-cut `α ≥ 1` unique maximizer (`γ = π`, including `α = 1`):**
for all `1 ≤ α` and all `s ≠ π`, `phiBessel α π s < phiBessel α π π`. -/
theorem besselSaddle_pi_unique_of_ge_one {α : ℝ} (hα : 1 ≤ α) {s : ℝ} (hs : s ≠ Real.pi) :
    phiBessel α Real.pi s < phiBessel α Real.pi Real.pi := by
  unfold phiBessel
  rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, Real.cos_pi]
  let u : ℝ := s - Real.pi
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hs
  have hcos_s : Real.cos s = -Real.cos u := by
    have : s = u + Real.pi := by dsimp only [u]; ring
    rw [this, Real.cos_add_pi]
  have hhalf : 1 - Real.cos u = 2 * (Real.sin (u / 2)) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    have hsq := Real.sin_sq_add_cos_sq (u / 2)
    linarith
  have hsin_lt : |Real.sin (u / 2)| < |u / 2| := abs_sin_lt_abs_of_ne_zero (div_ne_zero hu_ne two_ne_zero)
  have hsin_sq_lt : (Real.sin (u / 2)) ^ 2 < (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin (u / 2))]) hsin_lt
  have h1 : 1 - Real.cos u < (1 / 2) * u ^ 2 := by linarith
  have h2 : (1 / 2) * u ^ 2 ≤ (α / 2) * u ^ 2 := by nlinarith [sq_nonneg u]
  rw [hcos_s]
  change -Real.cos u - (α / 2) * u ^ 2 < -1
  linarith

/-- **Part (4) Model 2 — Branch-cut `0 < α < 1` spontaneous symmetry-breaking saddle (`γ = π`):**
there exists a unique `t_+ ∈ (0, π)` solving `Real.sin t_+ = α * (π - t_+)`, and `t_+` is the
unique strict global maximizer of `phiBessel α π` on `Set.Iic π`. -/
theorem existsUnique_besselSaddle_pi_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃! tPlus : ℝ, tPlus ∈ Set.Ioo 0 Real.pi ∧
      Real.sin tPlus = α * (Real.pi - tPlus) ∧
      (∀ t' ∈ Set.Ioo 0 Real.pi, Real.sin t' = α * (Real.pi - t') → t' = tPlus) ∧
      ∀ s ∈ Set.Iic Real.pi, s ≠ tPlus → phiBessel α Real.pi s < phiBessel α Real.pi tPlus := by
  let h : ℝ → ℝ := fun u => Real.sin u - α * u
  have hh_cont : Continuous h := Real.continuous_sin.sub (continuous_const.mul continuous_id)
  have hh_deriv : ∀ u, HasDerivAt h (Real.cos u - α) u := fun u =>
    (Real.hasDerivAt_sin u).sub (by simpa using (hasDerivAt_id u).const_mul α)
  let uc : ℝ := Real.arccos α
  have huc_pos : 0 < uc := Real.arccos_pos.mpr hα1
  have huc_lt_pi : uc < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos_uc : Real.cos uc = α := Real.cos_arccos (by linarith) hα1.le
  have hh_mono : StrictMonoOn h (Set.Icc 0 uc) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 uc) hh_cont.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu; rw [(hh_deriv u).deriv]
    have : α < Real.cos u := by
      rw [← hcos_uc]
      exact Real.strictAntiOn_cos ⟨hu.1.le, hu.2.le.trans huc_lt_pi.le⟩ ⟨huc_pos.le, huc_lt_pi.le⟩ hu.2
    linarith
  have hh_anti : StrictAntiOn h (Set.Icc uc Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc uc Real.pi) hh_cont.continuousOn fun u hu => ?_
    rw [interior_Icc] at hu; rw [(hh_deriv u).deriv]
    have : Real.cos u < α := by
      rw [← hcos_uc]
      exact Real.strictAntiOn_cos ⟨huc_pos.le, huc_lt_pi.le⟩ ⟨huc_pos.le.trans hu.1.le, hu.2.le⟩ hu.1
    linarith
  have hh_uc_pos : 0 < h uc := by
    have h0 : h 0 = 0 := by simp [h]
    rw [← h0]; exact hh_mono ⟨le_rfl, huc_pos.le⟩ ⟨huc_pos.le, le_rfl⟩ huc_pos
  have hh_pi_neg : h Real.pi < 0 := by dsimp only [h]; rw [Real.sin_pi]; nlinarith [Real.pi_pos]
  obtain ⟨uStar, huStar_mem, huStar_zero⟩ :=
    intermediate_value_Icc' huc_lt_pi.le hh_cont.continuousOn ⟨hh_pi_neg.le, hh_uc_pos.le⟩
  have huStar_gt_uc : uc < uStar := by
    rcases eq_or_lt_of_le huStar_mem.1 with heq | hlt
    · subst heq; linarith
    · exact hlt
  have huStar_lt_pi : uStar < Real.pi := by
    rcases eq_or_lt_of_le huStar_mem.2 with heq | hlt
    · subst heq; linarith
    · exact hlt
  let tPlus : ℝ := Real.pi - uStar
  have htPlus_mem : tPlus ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hsin_tPlus : Real.sin tPlus = α * (Real.pi - tPlus) := by
    dsimp only [tPlus]; rw [Real.sin_pi_sub]
    dsimp only [h] at huStar_zero; linarith
  -- `phiBessel α π` is `StrictMonoOn [0, tPlus]` and `StrictAntiOn [tPlus, π]`
  have hphi_cont : Continuous (phiBessel α Real.pi) :=
    Real.continuous_cos.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  have hderiv_eq : ∀ t, -(Real.sin t) - α * (t - Real.pi) = -h (Real.pi - t) := fun t => by
    dsimp only [h]; rw [Real.sin_pi_sub]; ring
  have hphi_mono : StrictMonoOn (phiBessel α Real.pi) (Set.Icc 0 tPlus) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 tPlus) hphi_cont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_phiBessel α Real.pi t).deriv, hderiv_eq]
    have hu_gt : uStar < Real.pi - t := by dsimp only [tPlus] at ht; linarith [ht.2]
    have hu_lt : Real.pi - t < Real.pi := by linarith [ht.1]
    have hlt : h (Real.pi - t) < h uStar :=
      hh_anti huStar_mem ⟨huStar_gt_uc.le.trans hu_gt.le, hu_lt.le⟩ hu_gt
    linarith
  have hphi_anti : StrictAntiOn (phiBessel α Real.pi) (Set.Icc tPlus Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc tPlus Real.pi) hphi_cont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_phiBessel α Real.pi t).deriv, hderiv_eq]
    have hu_pos : 0 < Real.pi - t := by linarith [ht.2]
    have hu_lt : Real.pi - t < uStar := by dsimp only [tPlus] at ht; linarith [ht.1]
    have hpos : 0 < h (Real.pi - t) := by
      by_cases hle : Real.pi - t ≤ uc
      · have h0 : h 0 = 0 := by simp [h]
        rw [← h0]; exact hh_mono ⟨le_rfl, huc_pos.le⟩ ⟨hu_pos.le, hle⟩ hu_pos
      · push Not at hle
        have hgt := hh_anti ⟨hle.le, hu_lt.le.trans huStar_lt_pi.le⟩ huStar_mem hu_lt
        linarith
    linarith
  have hmax_0pi : ∀ s ∈ Set.Icc 0 Real.pi, s ≠ tPlus → phiBessel α Real.pi s < phiBessel α Real.pi tPlus := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hphi_mono ⟨hs.1, hlt.le⟩ ⟨htPlus_mem.1.le, le_rfl⟩ hlt
    · exact hphi_anti ⟨le_rfl, htPlus_mem.2.le⟩ ⟨hgt.le, hs.2⟩ hgt
  have hmax_Iic : ∀ s ∈ Set.Iic Real.pi, s ≠ tPlus → phiBessel α Real.pi s < phiBessel α Real.pi tPlus := by
    intro s hs hs_ne
    by_cases hs0 : 0 ≤ s
    · exact hmax_0pi s ⟨hs0, hs⟩ hs_ne
    · push Not at hs0
      -- Compare `s < 0` with `s' := |wrap s| ∈ [0, π]`
      let s' : ℝ := |wrap s|
      have hs'_mem : s' ∈ Set.Icc 0 Real.pi :=
        ⟨abs_nonneg _, abs_le.mpr ⟨(wrap_gt_neg_pi s).le, wrap_le_pi s⟩⟩
      have hlt_s' : phiBessel α Real.pi s < phiBessel α Real.pi s' := by
        unfold phiBessel
        obtain ⟨k, hk⟩ := wrap_sub_eq_int_mul s
        have hcos : Real.cos s' = Real.cos s := by
          have : s = wrap s + 2 * Real.pi * (k : ℝ) := by linarith
          rw [this, cos_add_int_mul_two_pi]; exact Real.cos_abs _
        rw [hcos]
        have hsq : (s' - Real.pi) ^ 2 < (s - Real.pi) ^ 2 := by
          have h1 : |s' - Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith [hs'_mem.1], by linarith [hs'_mem.2]⟩
          have h2 : Real.pi < |s - Real.pi| := by rw [abs_of_neg (by linarith [Real.pi_pos])]; linarith
          rw [← sq_abs (s' - Real.pi), ← sq_abs (s - Real.pi)]
          exact sq_lt_sq' (by linarith [abs_nonneg (s' - Real.pi)]) (lt_of_le_of_lt h1 h2)
        nlinarith
      by_cases heq : s' = tPlus
      · rwa [heq] at hlt_s'
      · exact hlt_s'.trans (hmax_0pi s' hs'_mem heq)
  have huniq_root : ∀ t' ∈ Set.Ioo 0 Real.pi, Real.sin t' = α * (Real.pi - t') → t' = tPlus := by
    intro t' ht'_mem ht'_sin
    let u' : ℝ := Real.pi - t'
    have hu'_pos : 0 < u' := by dsimp only [u']; linarith [ht'_mem.2]
    have hu'_lt_pi : u' < Real.pi := by dsimp only [u']; linarith [ht'_mem.1]
    have hu'_zero : h u' = 0 := by
      dsimp only [h, u']; rw [Real.sin_pi_sub]; linarith
    by_cases hle : u' ≤ uc
    · have h0 : h 0 = 0 := by simp [h]
      have hpos : 0 < h u' := by
        rw [← h0]; exact hh_mono ⟨le_rfl, huc_pos.le⟩ ⟨hu'_pos.le, hle⟩ hu'_pos
      linarith
    · push Not at hle
      have hu'_eq : u' = uStar :=
        hh_anti.injOn ⟨hle.le, hu'_lt_pi.le⟩ huStar_mem (by linarith [huStar_zero, hu'_zero])
      dsimp only [u', tPlus] at hu'_eq ⊢; linarith
  exact ⟨tPlus, ⟨htPlus_mem, hsin_tPlus, huniq_root, hmax_Iic⟩,
    fun t' ⟨ht'_mem, ht'_sin, _, _⟩ => huniq_root t' ht'_mem ht'_sin⟩

/-- **Part (4) Model 2 — Strict comparison with linear saddle (`(α / (1 + α)) γ < t_*`):**
for `0 < α`, `0 < γ < π`, and any `t ∈ (0, γ)` solving `Real.sin t = α * (γ - t)`,
we have `(α / (1 + α)) * γ < t`. -/
theorem besselSaddle_gt_linear {α γ t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (heq : Real.sin t = α * (γ - t)) :
    (α / (1 + α)) * γ < t := by
  have hlt : Real.sin t < t := Real.sin_lt ht
  have h1 : α * γ < (1 + α) * t := by linarith
  have hden : 0 < 1 + α := by linarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; linarith

/-- **Part (4) Model 2 — Endpoint limits of the non-cut saddle `t_*(α, γ)` (`0 < γ < π`):**
for any family `t : ℝ → ℝ` satisfying `t α ∈ (0, γ)` and `Real.sin (t α) = α * (γ - t α)` for `α > 0`:
1. `t α → 0` as `α → 0⁺` (`𝓝[>] 0`),
2. `t α → γ` as `α → +∞` (`atTop`). -/
theorem besselSaddle_noncut_endpoint_limits {γ : ℝ} (hγ0 : 0 < γ) (hγpi : γ < Real.pi)
    {t : ℝ → ℝ} (ht_mem : ∀ {α}, 0 < α → t α ∈ Set.Ioo 0 γ)
    (ht_eq : ∀ {α}, 0 < α → Real.sin (t α) = α * (γ - t α)) :
    Tendsto t (𝓝[>] 0) (𝓝 0) ∧ Tendsto t atTop (𝓝 γ) := by
  constructor
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (γ / 2)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by linarith)
    have hε'_le_γ : ε' ≤ γ := (min_le_right _ _).trans (by linarith)
    obtain ⟨s0, hs0_mem, hs0_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hε'_le_γ) Real.continuous_sin.continuousOn
    have hc_pos : 0 < Real.sin s0 :=
      Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε'_pos hs0_mem.1) (lt_of_le_of_lt hs0_mem.2 hγpi)
    refine ⟨Real.sin s0 / γ, div_pos hc_pos hγ0, fun α hα0 hdist => ?_⟩
    have hα_pos : 0 < α := hα0
    have hα_lt : α < Real.sin s0 / γ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist; exact hdist
    have hm := ht_mem hα_pos
    have hlt_ε' : t α < ε' := by
      by_contra hge; push Not at hge
      have hsin_lb : Real.sin s0 ≤ Real.sin (t α) := hs0_min ⟨hge, hm.2.le⟩
      have hsin_ub : Real.sin (t α) < Real.sin s0 := by
        rw [ht_eq hα_pos]
        have h1 : α * (γ - t α) ≤ α * γ := by nlinarith [hm.1]
        have h2 : α * γ < Real.sin s0 := (lt_div_iff₀ hγ0).mp hα_lt
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]
    exact lt_of_lt_of_le hlt_ε' ((min_le_left _ _).trans (by linarith))
  · rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 (2 / ε), fun α hα => ?_⟩
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hα)
    have hm := ht_mem hα_pos
    have hdiff : γ - t α = Real.sin (t α) / α := by
      rw [ht_eq hα_pos]; field_simp [hα_pos.ne']
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [hm.2]), hdiff]
    have hsin_le : Real.sin (t α) ≤ 1 := Real.sin_le_one _
    have h1 : Real.sin (t α) / α ≤ 1 / α := div_le_div_of_nonneg_right hsin_le hα_pos.le
    have h2 : 1 / α ≤ ε / 2 := by
      have hge : 2 / ε ≤ α := le_trans (le_max_right _ _) hα
      rw [div_le_iff₀ hα_pos]
      have := (div_le_iff₀ hε).mp hge
      linarith
    linarith

/-- **Part (4) Model 2 — Endpoint limits of the branch-cut saddle `t_+(α)` (`γ = π`, `0 < α < 1`):**
for any family `t : ℝ → ℝ` satisfying `t α ∈ (0, π)` and `Real.sin (t α) = α * (π - t α)` for `0 < α < 1`:
1. `t α → 0` as `α → 0⁺` (`𝓝[>] 0`),
2. `t α → π` as `α → 1⁻` (`𝓝[<] 1`). -/
theorem besselSaddle_pi_endpoint_limits {t : ℝ → ℝ}
    (ht_mem : ∀ {α}, 0 < α → α < 1 → t α ∈ Set.Ioo 0 Real.pi)
    (ht_eq : ∀ {α}, 0 < α → α < 1 → Real.sin (t α) = α * (Real.pi - t α)) :
    Tendsto t (𝓝[>] 0) (𝓝 0) ∧ Tendsto t (𝓝[<] 1) (𝓝 Real.pi) := by
  constructor
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (Real.pi / 4)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by positivity)
    -- For `0 < α < 1/2`, `u = π - t α` satisfies `sin u / u = α < 1/2`, so `u > π/4` (since on `(0, π/4]`, `sin u / u ≥ sin(π/4)/(π/4) > 1/2`!)
    -- Actually even simpler: on `[ε', π - π/4]`, `sin t ≥ min > 0`! Wait: `t ∈ [ε', π - ε']`?
    -- Check `t` near `π`: if `t ∈ (π/2, π)`, `u = π - t ∈ (0, π/2)`, `sin t = sin u ≥ (2/π) * u` (Jordan's inequality: `sin u ≥ (2/π) u` on `[0, π/2]`),
    -- OR directly: on `[0, π/2]`, `u ↦ sin u / u`? Wait: `sin u = α u`, so `cos u` on `[0, arccos α]`:
    -- If `0 < u ≤ Real.pi / 4`: `cos s ≥ cos(π/4) = √2/2 > 1/2` on `[0, u]`, so by MVT `sin u ≥ (1/2) u > α u` for `α < 1/2`!
    -- Therefore for `0 < α < 1/2`, `u = π - t α > π / 4`, i.e., `t α < 3 π / 4`!
    -- And on the compact interval `[ε', 3 π / 4]`, `sin t` has positive minimum `c > 0`!
    have hcompact_le : ε' ≤ 3 * Real.pi / 4 := (min_le_right _ _).trans (by linarith [Real.pi_pos])
    obtain ⟨s0, hs0_mem, hs0_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hcompact_le) Real.continuous_sin.continuousOn
    have hc_pos : 0 < Real.sin s0 :=
      Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε'_pos hs0_mem.1) (lt_of_le_of_lt hs0_mem.2 (by linarith [Real.pi_pos]))
    let δ : ℝ := min (1 / 2) (Real.sin s0 / Real.pi)
    refine ⟨δ, lt_min (by norm_num) (div_pos hc_pos Real.pi_pos), fun α hα0 hdist => ?_⟩
    have hα_pos : 0 < α := hα0
    have hα_lt_δ : α < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist; exact hdist
    have hα_lt_half : α < 1 / 2 := lt_of_lt_of_le hα_lt_δ (min_le_left _ _)
    have hα_lt1 : α < 1 := by linarith
    have hm := ht_mem hα_pos hα_lt1
    have heq := ht_eq hα_pos hα_lt1
    -- Show `t α ≤ 3 π / 4` (i.e., `π / 4 ≤ u = π - t α`)
    have ht_le_3pi4 : t α ≤ 3 * Real.pi / 4 := by
      by_contra hgt; push Not at hgt
      let u : ℝ := Real.pi - t α
      have hu_pos : 0 < u := by linarith [hm.2]
      have hu_lt : u < Real.pi / 4 := by linarith
      have hsin_u : Real.sin u = α * u := by dsimp only [u]; rw [Real.sin_pi_sub]; exact heq
      -- On `[0, u]`, `deriv (fun y => Real.sin y - (1/2) * y) y = cos y - 1/2 > 0` since `y ≤ π/4 < π/3`
      have hmono : StrictMonoOn (fun y => Real.sin y - (1 / 2) * y) (Set.Icc 0 u) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc 0 u)
          (Real.continuous_sin.sub (continuous_const.mul continuous_id)).continuousOn fun y hy => ?_
        rw [interior_Icc] at hy
        have hd : HasDerivAt (fun y => Real.sin y - (1 / 2) * y) (Real.cos y - 1 / 2) y :=
          (Real.hasDerivAt_sin y).sub (by simpa using (hasDerivAt_id y).const_mul (1 / 2 : ℝ))
        rw [hd.deriv]
        have hcos_gt : 1 / 2 < Real.cos y := by
          rw [← Real.cos_pi_div_three]
          exact Real.strictAntiOn_cos ⟨hy.1.le, (hy.2.trans hu_lt).le.trans (by linarith [Real.pi_pos])⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos, hy.2, hu_lt])
        linarith
      have hgt0 := hmono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos
      simp only [Real.sin_zero, mul_zero, sub_zero] at hgt0
      nlinarith
    have hlt_ε' : t α < ε' := by
      by_contra hge; push Not at hge
      have hsin_lb : Real.sin s0 ≤ Real.sin (t α) := hs0_min ⟨hge, ht_le_3pi4⟩
      have hα_lt_c : α < Real.sin s0 / Real.pi := lt_of_lt_of_le hα_lt_δ (min_le_right _ _)
      have h1 : α * (Real.pi - t α) ≤ α * Real.pi := by nlinarith [hm.1]
      have h2 : α * Real.pi < Real.sin s0 := (lt_div_iff₀ Real.pi_pos).mp hα_lt_c
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hm.1]
    exact lt_of_lt_of_le hlt_ε' ((min_le_left _ _).trans (by linarith))
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let ε' : ℝ := min (ε / 2) (Real.pi / 2)
    have hε'_pos : 0 < ε' := lt_min (by linarith) (by positivity)
    have hε'_le_pi : ε' ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
    -- Continuous function `u ↦ sin u / u` attains a maximum `m < 1` on compact `[ε', π]`
    have hcont_q : ContinuousOn (fun u : ℝ => Real.sin u / u) (Set.Icc ε' Real.pi) :=
      Real.continuous_sin.continuousOn.div continuousOn_id (fun u hu => (lt_of_lt_of_le hε'_pos hu.1).ne')
    obtain ⟨u0, hu0_mem, hu0_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hε'_le_pi) hcont_q
    have hu0_pos : 0 < u0 := lt_of_lt_of_le hε'_pos hu0_mem.1
    have hm_lt1 : Real.sin u0 / u0 < 1 := (div_lt_one hu0_pos).mpr (Real.sin_lt hu0_pos)
    let δ : ℝ := min (1 / 2) (1 - Real.sin u0 / u0)
    refine ⟨δ, lt_min (by norm_num) (by linarith), fun α hα1 hdist => ?_⟩
    have hα_lt1 : α < 1 := hα1
    have h1mα : 1 - α < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)] at hdist; exact hdist
    have hα_pos : 0 < α := by linarith [min_le_left (1 / 2) (1 - Real.sin u0 / u0)]
    have hα_gt_m : Real.sin u0 / u0 < α := by linarith [min_le_right (1 / 2) (1 - Real.sin u0 / u0)]
    have hm := ht_mem hα_pos hα_lt1
    have heq := ht_eq hα_pos hα_lt1
    let u : ℝ := Real.pi - t α
    have hu_pos : 0 < u := by linarith [hm.2]
    have hu_lt_pi : u < Real.pi := by linarith [hm.1]
    have hu_lt_ε' : u < ε' := by
      by_contra hge; push Not at hge
      have hle : Real.sin u / u ≤ Real.sin u0 / u0 := hu0_max ⟨hge, hu_lt_pi.le⟩
      have hrat : Real.sin u / u = α := by
        dsimp only [u] at hu_pos ⊢
        rw [Real.sin_pi_sub, heq, mul_div_cancel_right₀ _ hu_pos.ne']
      linarith
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos hu_pos]
    exact lt_of_lt_of_le hu_lt_ε' ((min_le_left _ _).trans (by linarith))

/-- **Part (4) Model 2 — Non-cut finite scaling (`σ(x)² / x → α ∈ (0, ∞)`, `wrap γ < π`):**
for `0 < α`, `wrap γ < π`, positive `σ : ℝ → ℝ` with `σ(x)² / x → α` as `x → ∞`, and `u, v ∈ ℓ¹(ℤ)`:
there exists a unique `t_* ∈ (-π, π)` solving `Real.sin t_* = α * (wrap γ - t_*)` (and strictly
maximizing `phiBessel α (wrap γ)` on all of `ℝ`), and whenever `localGen v t_* ≠ 0`,
`besselExpReg x γ (gaussReg (σ x)) u v → localGen u t_* / localGen v t_*`. -/
theorem part4_bessel_gauss_noncut_finite {α γ : ℝ} (hα : 0 < α) (hnc : wrap γ < Real.pi)
    {σ : ℝ → ℝ} (hσ_pos : ∀ x, 0 < σ x)
    (hscale : Tendsto (fun x : ℝ => (σ x) ^ 2 / x) atTop (𝓝 α))
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖)) :
    ∃! tStar : ℝ, tStar ∈ Set.Ioo (-Real.pi) Real.pi ∧
      Real.sin tStar = α * (wrap γ - tStar) ∧
      (∀ t' ∈ Set.Ioo (-Real.pi) Real.pi, Real.sin t' = α * (wrap γ - t') → t' = tStar) ∧
      (∀ s : ℝ, s ≠ tStar → phiBessel α (wrap γ) s < phiBessel α (wrap γ) tStar) ∧
      (localGen v tStar ≠ 0 →
        Tendsto (fun x : ℝ => besselExpReg x γ (gaussReg (σ x)) u v) atTop
          (𝓝 (localGen u tStar / localGen v tStar))) := by
  obtain ⟨tStar, ⟨htStar_mem, htStar_eq, htStar_uniq_root, htStar_max⟩, _⟩ :=
    existsUnique_besselSaddle_noncut hα (wrap_gt_neg_pi γ) hnc
  refine ⟨tStar, ⟨htStar_mem, htStar_eq, htStar_uniq_root, htStar_max, fun hv_ne => ?_⟩,
    fun t' ⟨hm', he', _, _, _⟩ => htStar_uniq_root t' hm' he'⟩
  have hnum := tendsto_bessel_gauss_laplace isClosed_univ hα
    ⟨1, zero_lt_one, Set.subset_univ _⟩ (fun s _ hne => by simpa [phiBessel] using htStar_max s hne)
    tendsto_id (tendsto_const_nhds (x := (1 : ℝ))) hscale
    (continuous_localGen hu) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hu)
  have hden := tendsto_bessel_gauss_laplace isClosed_univ hα
    ⟨1, zero_lt_one, Set.subset_univ _⟩ (fun s _ hne => by simpa [phiBessel] using htStar_max s hne)
    tendsto_id (tendsto_const_nhds (x := (1 : ℝ))) hscale
    (continuous_localGen hv) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hv)
  have hq := hnum.div hden hv_ne
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply, id_eq]
  rw [besselExpReg_wrap_gamma, besselExpReg_gauss_eq_unwrapped_ratio x (wrap γ) (hσ_pos x) hu hv]
  have hrew : ∀ s : ℝ, x * (1 * Real.cos s - ((σ x) ^ 2 / x / 2) * (s - wrap γ) ^ 2) =
      x * Real.cos s - ((σ x) ^ 2 / 2) * (s - wrap γ) ^ 2 := fun s => by
    field_simp [hx.ne']
  simp_rw [hrew, MeasureTheory.setIntegral_univ]
  rw [div_div_div_cancel_right₀ (integral_exp_bessel_gauss_ne_zero x (wrap γ) (hσ_pos x))]

/-- **Part (4) Model 2 — Branch-cut `α ≥ 1` (including `α = 1`, `γ = (2 k + 1) π`):**
for `1 ≤ α`, `k : ℤ`, positive `σ : ℝ → ℝ` with `σ(x)² / x → α`, and `u, v ∈ ℓ¹(ℤ)` with
`localGen v π ≠ 0`, `besselExpReg x ((2 k + 1) π) (gaussReg (σ x)) u v → localGen u π / localGen v π`. -/
theorem part4_bessel_gauss_pi_ge_one {α : ℝ} (hα : 1 ≤ α) (k : ℤ)
    {σ : ℝ → ℝ} (hσ_pos : ∀ x, 0 < σ x)
    (hscale : Tendsto (fun x : ℝ => (σ x) ^ 2 / x) atTop (𝓝 α))
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hv_ne : localGen v Real.pi ≠ 0) :
    Tendsto (fun x : ℝ => besselExpReg x ((2 * (k : ℝ) + 1) * Real.pi) (gaussReg (σ x)) u v) atTop
      (𝓝 (localGen u Real.pi / localGen v Real.pi)) := by
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hmax_pi : ∀ s ∈ (Set.univ : Set ℝ), s ≠ Real.pi →
      1 * Real.cos s - (α / 2) * (s - Real.pi) ^ 2 < 1 * Real.cos Real.pi - (α / 2) * (Real.pi - Real.pi) ^ 2 := by
    intro s _ hne
    have h := besselSaddle_pi_unique_of_ge_one hα hne
    unfold phiBessel at h
    simpa only [one_mul] using h
  have hnum := tendsto_bessel_gauss_laplace isClosed_univ (t0 := Real.pi) (b0 := 1) (a0 := α) (γ := Real.pi)
    hα_pos ⟨1, zero_lt_one, Set.subset_univ _⟩ hmax_pi
    tendsto_id (tendsto_const_nhds (x := (1 : ℝ))) hscale
    (continuous_localGen hu) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hu)
  have hden := tendsto_bessel_gauss_laplace isClosed_univ (t0 := Real.pi) (b0 := 1) (a0 := α) (γ := Real.pi)
    hα_pos ⟨1, zero_lt_one, Set.subset_univ _⟩ hmax_pi
    tendsto_id (tendsto_const_nhds (x := (1 : ℝ))) hscale
    (continuous_localGen hv) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hv)
  have hq := hnum.div hden hv_ne
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply, id_eq]
  have hper : besselExpReg x ((2 * (k : ℝ) + 1) * Real.pi) (gaussReg (σ x)) u v =
      besselExpReg x Real.pi (gaussReg (σ x)) u v := by
    have heq : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + 2 * Real.pi * (k : ℝ) := by ring
    unfold besselExpReg
    rw [heq, besselNumReg_periodic_gamma, besselNumReg_periodic_gamma]
  rw [hper, besselExpReg_gauss_eq_unwrapped_ratio x Real.pi (hσ_pos x) hu hv]
  have hrew : ∀ s : ℝ, x * (1 * Real.cos s - ((σ x) ^ 2 / x / 2) * (s - Real.pi) ^ 2) =
      x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2 := fun s => by
    field_simp [hx.ne']
  simp_rw [hrew, MeasureTheory.setIntegral_univ]
  rw [div_div_div_cancel_right₀ (integral_exp_bessel_gauss_ne_zero x Real.pi (hσ_pos x))]

/-- **Part (4) Model 2 — Branch-cut `0 < α < 1` symmetric saddle pair (`γ = (2 k + 1) π`):**
for `0 < α < 1`, `k : ℤ`, positive `σ : ℝ → ℝ` with `σ(x)² / x → α`, and `u, v ∈ ℓ¹(ℤ)`:
there exists a unique `t_+ ∈ (0, π)` solving `Real.sin t_+ = α * (π - t_+)` (and strictly
maximizing `phiBessel α π` on `Set.Iic π`), and whenever `localGen v t_+ + localGen v (-t_+) ≠ 0`,
`besselExpReg x ((2 k + 1) π) (gaussReg (σ x)) u v → (localGen u t_+ + localGen u (-t_+)) / (localGen v t_+ + localGen v (-t_+))`. -/
theorem part4_bessel_gauss_pi_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℤ)
    {σ : ℝ → ℝ} (hσ_pos : ∀ x, 0 < σ x)
    (hscale : Tendsto (fun x : ℝ => (σ x) ^ 2 / x) atTop (𝓝 α))
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖)) :
    ∃! tPlus : ℝ, tPlus ∈ Set.Ioo 0 Real.pi ∧
      Real.sin tPlus = α * (Real.pi - tPlus) ∧
      (∀ t' ∈ Set.Ioo 0 Real.pi, Real.sin t' = α * (Real.pi - t') → t' = tPlus) ∧
      (∀ s ∈ Set.Iic Real.pi, s ≠ tPlus → phiBessel α Real.pi s < phiBessel α Real.pi tPlus) ∧
      (localGen v tPlus + localGen v (-tPlus) ≠ 0 →
        Tendsto (fun x : ℝ => besselExpReg x ((2 * (k : ℝ) + 1) * Real.pi) (gaussReg (σ x)) u v) atTop
          (𝓝 ((localGen u tPlus + localGen u (-tPlus)) / (localGen v tPlus + localGen v (-tPlus))))) := by
  obtain ⟨tPlus, ⟨htPlus_mem, htPlus_eq, htPlus_uniq_root, htPlus_max⟩, _⟩ :=
    existsUnique_besselSaddle_pi_of_lt_one hα0 hα1
  refine ⟨tPlus, ⟨htPlus_mem, htPlus_eq, htPlus_uniq_root, htPlus_max, fun hv_ne => ?_⟩,
    fun t' ⟨hm', he', _, _, _⟩ => htPlus_uniq_root t' hm' he'⟩
  have hball : ∃ ρ > 0, Set.Icc (tPlus - ρ) (tPlus + ρ) ⊆ Set.Iic Real.pi :=
    ⟨(Real.pi - tPlus) / 2, by linarith [htPlus_mem.2], fun s hs => by
      simp only [Set.mem_Icc, Set.mem_Iic] at hs ⊢; linarith [htPlus_mem.2]⟩
  have hnum := tendsto_bessel_gauss_laplace isClosed_Iic hα0 hball
    (fun s hs hne => by simpa [phiBessel] using htPlus_max s hs hne)
    tendsto_id (tendsto_const_nhds (x := (1 : ℝ))) hscale
    (H := fun s => localGen u s + localGen u (-s))
    ((continuous_localGen hu).fun_add ((continuous_localGen hu).comp continuous_neg))
    (M := 2 * ∑' j : ℤ, ‖u j‖) (mul_nonneg two_pos.le (tsum_nonneg fun _ => norm_nonneg _))
    (fun s => (norm_add_le _ _).trans (by linarith [norm_localGen_le hu s, norm_localGen_le hu (-s)]))
  have hden := tendsto_bessel_gauss_laplace isClosed_Iic hα0 hball
    (fun s hs hne => by simpa [phiBessel] using htPlus_max s hs hne)
    tendsto_id (tendsto_const_nhds (x := (1 : ℝ))) hscale
    (H := fun s => localGen v s + localGen v (-s))
    ((continuous_localGen hv).fun_add ((continuous_localGen hv).comp continuous_neg))
    (M := 2 * ∑' j : ℤ, ‖v j‖) (mul_nonneg two_pos.le (tsum_nonneg fun _ => norm_nonneg _))
    (fun s => (norm_add_le _ _).trans (by linarith [norm_localGen_le hv s, norm_localGen_le hv (-s)]))
  have hq := hnum.div hden hv_ne
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp only [Pi.div_apply, id_eq]
  have hper : besselExpReg x ((2 * (k : ℝ) + 1) * Real.pi) (gaussReg (σ x)) u v =
      besselExpReg x Real.pi (gaussReg (σ x)) u v := by
    have heq : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + 2 * Real.pi * (k : ℝ) := by ring
    unfold besselExpReg
    rw [heq, besselNumReg_periodic_gamma, besselNumReg_periodic_gamma]
  rw [hper, besselExpReg_gauss_eq_unwrapped_ratio x Real.pi (hσ_pos x) hu hv,
    bessel_gauss_integral_pi_fold x (hσ_pos x) hu, bessel_gauss_integral_pi_fold x (hσ_pos x) hv]
  have hrew : ∀ s : ℝ, x * (1 * Real.cos s - ((σ x) ^ 2 / x / 2) * (s - Real.pi) ^ 2) =
      x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2 := fun s => by
    field_simp [hx.ne']
  simp_rw [hrew]
  have hW_pos : 0 < ∫ s in Set.Iic Real.pi, Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) := by
    have hint : Integrable (fun s : ℝ => Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2)) volume := by
      have h := integrable_bessel_gauss_general 1 x ((σ x) ^ 2) Real.pi (pow_pos (hσ_pos x) 2) zero_lt_one
        (continuous_const (y := (1 : ℂ))) (M := 1) (fun _ => by simp)
      exact h.re.congr (Filter.Eventually.of_forall fun s => by
        dsimp only; rw [one_mul, mul_one]; exact Complex.ofReal_re _)
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ Set.Iic Real.pi := fun s hs => hs.2.trans (by linarith [Real.pi_gt_three])
    have hlow : (0 : ℝ) < Real.exp (-|x| - ((σ x) ^ 2 / 2) * Real.pi ^ 2) := Real.exp_pos _
    have h1 : ∫ _ in Set.Icc (0 : ℝ) 1, Real.exp (-|x| - ((σ x) ^ 2 / 2) * Real.pi ^ 2) ≤
        ∫ s in Set.Icc (0 : ℝ) 1, Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        hint.integrableOn measurableSet_Icc fun s hs => ?_
      refine Real.exp_le_exp.mpr ?_
      have hxcos : -|x| ≤ x * Real.cos s := by
        have h := neg_abs_le (x * Real.cos s)
        rw [abs_mul] at h
        have := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (abs_nonneg x)
        linarith
      have hsq : (s - Real.pi) ^ 2 ≤ Real.pi ^ 2 := by
        have : |s - Real.pi| ≤ Real.pi := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, Real.pi_gt_three]⟩
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg Real.pi_pos.le])
      nlinarith [sq_nonneg (σ x)]
    have h2 : ∫ s in Set.Icc (0 : ℝ) 1, Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) ≤
        ∫ s in Set.Iic Real.pi, Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) :=
      setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)] at h1
    linarith
  have hWC_ne : (∫ s in Set.Iic Real.pi, (Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) : ℂ)) ≠ 0 := by
    have heq : (∫ s in Set.Iic Real.pi, (Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) : ℂ)) =
        ((∫ s in Set.Iic Real.pi, Real.exp (x * Real.cos s - ((σ x) ^ 2 / 2) * (s - Real.pi) ^ 2) : ℝ) : ℂ) :=
      integral_ofReal
    rw [heq]; exact_mod_cast hW_pos.ne'
  rw [div_div_div_cancel_right₀ hWC_ne]

/-- **Part (4) Model 2 — Branch-cut `0 < α < 1` denominator-zero witness (`α = 2 / π`, `t_+ = π / 2`):**
for `v j = if j = 1 then 1 else 0`, we have `localMom v 0 = 1 ≠ 0` and `localGen v π = -1 ≠ 0`,
yet at `α = 2 / π ∈ (0, 1)` the unique saddle `t_+ = π / 2` satisfies
`localGen v t_+ + localGen v (-t_+) = i + (-i) = 0`, showing that the non-vanishing denominator
condition `localGen v t_+ + localGen v (-t_+) ≠ 0` in `part4_bessel_gauss_pi_lt_one` is not implied
by `localMom v 0 ≠ 0` and `localGen v π ≠ 0` (the denominator-zero locus is nonempty). -/
theorem part4_bessel_gauss_pi_lt_one_den_zero_witness :
    let α : ℝ := 2 / Real.pi
    let tPlus : ℝ := Real.pi / 2
    let v : ℤ → ℂ := fun j => if j = 1 then 1 else 0
    0 < α ∧ α < 1 ∧ tPlus ∈ Set.Ioo 0 Real.pi ∧
    Real.sin tPlus = α * (Real.pi - tPlus) ∧
    (∀ t' ∈ Set.Ioo 0 Real.pi, Real.sin t' = α * (Real.pi - t') → t' = tPlus) ∧
    (∀ s ∈ Set.Iic Real.pi, s ≠ tPlus → phiBessel α Real.pi s < phiBessel α Real.pi tPlus) ∧
    Summable (fun j => ‖v j‖) ∧
    localMom v 0 ≠ 0 ∧ localGen v Real.pi ≠ 0 ∧
    localGen v tPlus + localGen v (-tPlus) = 0 := by
  intro α tPlus v
  have hα0 : 0 < α := by dsimp only [α]; positivity
  have hα1 : α < 1 := by
    dsimp only [α]; rw [div_lt_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have ht_mem : tPlus ∈ Set.Ioo 0 Real.pi := ⟨by dsimp only [tPlus]; positivity, by dsimp only [tPlus]; linarith [Real.pi_pos]⟩
  have hsin : Real.sin tPlus = α * (Real.pi - tPlus) := by
    dsimp only [α, tPlus]; rw [Real.sin_pi_div_two]; field_simp [Real.pi_ne_zero]; ring
  obtain ⟨t0, ⟨_, _, ht0_uniq_root, ht0_max⟩, _⟩ := existsUnique_besselSaddle_pi_of_lt_one hα0 hα1
  have ht_eq_t0 : tPlus = t0 := ht0_uniq_root tPlus ht_mem hsin
  have ht_uniq_root : ∀ t' ∈ Set.Ioo 0 Real.pi, Real.sin t' = α * (Real.pi - t') → t' = tPlus := by
    intro t' ht' hsin'; rw [ht_eq_t0]; exact ht0_uniq_root t' ht' hsin'
  have ht_max : ∀ s ∈ Set.Iic Real.pi, s ≠ tPlus → phiBessel α Real.pi s < phiBessel α Real.pi tPlus := by
    rw [ht_eq_t0]; exact ht0_max
  have hv_sum : Summable (fun j => ‖v j‖) :=
    summable_of_ne_finset_zero (s := ({1} : Finset ℤ)) fun j hj => by
      have : j ≠ 1 := by simpa using hj
      simp [v, this]
  have hloc : ∀ t : ℝ, localGen v t = Complex.exp (Complex.I * (t : ℂ)) := fun t => by
    unfold localGen
    rw [tsum_eq_single (1 : ℤ) (fun j hj => by simp [v, hj])]
    simp [v]
  have hmom0 : localMom v 0 ≠ 0 := by
    rw [← localGen_zero, hloc 0]; simp
  have hloc_pi : localGen v Real.pi ≠ 0 := by
    rw [hloc Real.pi]; exact Complex.exp_ne_zero _
  have hsum_zero : localGen v tPlus + localGen v (-tPlus) = 0 := by
    rw [hloc tPlus, hloc (-tPlus), Complex.ofReal_neg, mul_neg]
    have hcos : Complex.exp (Complex.I * (tPlus : ℂ)) + Complex.exp (-(Complex.I * (tPlus : ℂ))) =
        2 * Complex.cos (tPlus : ℂ) := by
      rw [Complex.cos]; ring_nf
    rw [hcos, ← Complex.ofReal_cos]
    dsimp only [tPlus]; rw [Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero]
  exact ⟨hα0, hα1, ht_mem, hsin, ht_uniq_root, ht_max, hv_sum, hmom0, hloc_pi, hsum_zero⟩

/-- **Part (4) Model 2 — Supercritical scaling (`σ(x)² / x → +∞`) at EVERY `γ : ℝ`:**
for positive `σ : ℝ → ℝ` with `σ(x)² / x → +∞` as `x → ∞`, ANY `γ : ℝ`, and `u, v ∈ ℓ¹(ℤ)`
with `localGen v γ ≠ 0`, `besselExpReg x γ (gaussReg (σ x)) u v → localGen u γ / localGen v γ`. -/
theorem part4_bessel_gauss_infty_alpha (γ : ℝ) {σ : ℝ → ℝ} (hσ_pos : ∀ x, 0 < σ x)
    (hscale : Tendsto (fun x : ℝ => (σ x) ^ 2 / x) atTop atTop)
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hv_ne : localGen v γ ≠ 0) :
    Tendsto (fun x : ℝ => besselExpReg x γ (gaussReg (σ x)) u v) atTop
      (𝓝 (localGen u γ / localGen v γ)) := by
  have hΛ : Tendsto (fun x : ℝ => (σ x) ^ 2) atTop atTop := by
    have hge : ∀ᶠ x : ℝ in atTop, x ≤ (σ x) ^ 2 := by
      filter_upwards [hscale.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℝ)] with x h1 hx
      rwa [le_div_iff₀ hx, one_mul] at h1
    exact tendsto_atTop_mono' atTop hge tendsto_id
  have hb : Tendsto (fun x : ℝ => x / (σ x) ^ 2) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hscale).congr fun x => by simp [inv_div]
  have hmax : ∀ s ∈ (Set.univ : Set ℝ), s ≠ γ →
      0 * Real.cos s - (1 / 2) * (s - γ) ^ 2 < 0 * Real.cos γ - (1 / 2) * (γ - γ) ^ 2 := by
    intro s _ hne
    simp only [zero_mul, zero_sub, sub_self, zero_pow two_ne_zero, mul_zero]
    have hsq : 0 < (s - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    linarith
  have hnum := tendsto_bessel_gauss_laplace isClosed_univ zero_lt_one
    ⟨1, zero_lt_one, Set.subset_univ _⟩ hmax hΛ hb (tendsto_const_nhds (x := (1 : ℝ)))
    (continuous_localGen hu) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hu)
  have hden := tendsto_bessel_gauss_laplace isClosed_univ zero_lt_one
    ⟨1, zero_lt_one, Set.subset_univ _⟩ hmax hΛ hb (tendsto_const_nhds (x := (1 : ℝ)))
    (continuous_localGen hv) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hv)
  have hq := hnum.div hden hv_ne
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  dsimp only [Pi.div_apply]
  rw [besselExpReg_gauss_eq_unwrapped_ratio x γ (hσ_pos x) hu hv]
  have hrew : ∀ s : ℝ, (σ x) ^ 2 * (x / (σ x) ^ 2 * Real.cos s - (1 / 2) * (s - γ) ^ 2) =
      x * Real.cos s - ((σ x) ^ 2 / 2) * (s - γ) ^ 2 := fun s => by
    field_simp [(hσ_pos x).ne']
  simp_rw [hrew, MeasureTheory.setIntegral_univ]
  rw [div_div_div_cancel_right₀ (integral_exp_bessel_gauss_ne_zero x γ (hσ_pos x))]

/-- **Part (4) Model 2 — Subcritical scaling (`σ(x)² / x → 0`) at EVERY `γ : ℝ` (including `γ = π`):**
for ANY positive `σ : ℝ → ℝ` with `σ(x)² / x → 0` as `x → ∞` (whether `σ → 0`, bounded,
oscillating, or `σ → ∞` slowly), ANY `γ : ℝ`, and `u, v ∈ ℓ¹(ℤ)` with `localMom v 0 ≠ 0`:
`besselExpReg x γ (gaussReg (σ x)) u v → localMom u 0 / localMom v 0`. -/
theorem part4_bessel_gauss_zero_alpha (γ : ℝ) {σ : ℝ → ℝ} (hσ_pos : ∀ x, 0 < σ x)
    (hscale : Tendsto (fun x : ℝ => (σ x) ^ 2 / x) atTop (𝓝 0))
    {u v : ℤ → ℂ} (hu : Summable (fun j => ‖u j‖)) (hv : Summable (fun j => ‖v j‖))
    (hv0 : localMom v 0 ≠ 0) :
    Tendsto (fun x : ℝ => besselExpReg x γ (gaussReg (σ x)) u v) atTop
      (𝓝 (localMom u 0 / localMom v 0)) := by
  obtain ⟨c0, hc0_pos, hc0_lb⟩ := regGen_gaussReg_uniform_pos_le_one
  let C1 : ℝ := ∑' q : ℤ, gaussReg 1 q
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (by simp [gaussReg] : (0 : ℝ) < gaussReg 1 0)
    ((gaussReg_summable zero_lt_one).le_tsum 0 fun q _ => gaussReg_nonneg 1 q)
  have hsum_theta1 : Summable (fun m : ℤ => Real.exp (-(2 * Real.pi ^ 2) * (m : ℝ) ^ 2)) :=
    summable_exp_neg_mul_int_sq (by positivity)
  let C2 : ℝ := ∑' m : ℤ, Real.exp (-(2 * Real.pi ^ 2) * (m : ℝ) ^ 2)
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by simp : (0 : ℝ) < Real.exp (-(2 * Real.pi ^ 2) * ((0 : ℤ) : ℝ) ^ 2))
    (hsum_theta1.le_tsum 0 fun m _ => (Real.exp_pos _).le)
  -- Universal ratio bound `c_hi(s) / c_lo(s) ≤ K_reg * exp(π² s² / 2)` for ALL `s > 0`
  let K_reg : ℝ := max (C1 / c0) C2
  have hKreg_pos : 0 < K_reg := lt_of_lt_of_le (div_pos hC1_pos hc0_pos) (le_max_left _ _)
  have hreg_bounds : ∀ {s : ℝ}, 0 < s → ∃ clo chi : ℝ, 0 < clo ∧
      (∀ θ : ℝ, clo ≤ (regGen (gaussReg s) θ).re ∧ (regGen (gaussReg s) θ).re ≤ chi) ∧
      chi / clo ≤ K_reg * Real.exp (Real.pi ^ 2 * s ^ 2 / 2) := by
    intro s hs
    by_cases hs1 : s ≤ 1
    · refine ⟨c0, C1, hc0_pos, fun θ => ⟨hc0_lb hs hs1 θ, ?_⟩, ?_⟩
      · calc (regGen (gaussReg s) θ).re ≤ ‖regGen (gaussReg s) θ‖ := Complex.re_le_norm _
          _ ≤ ∑' q : ℤ, gaussReg s q := norm_regGen_le (gaussReg_nonneg s) (gaussReg_summable hs) θ
          _ ≤ C1 := (gaussReg_summable hs).tsum_le_tsum (fun q => by
              unfold gaussReg; refine Real.exp_le_exp.mpr ?_
              have hdiv := div_le_div_of_nonneg_left (sq_nonneg (q : ℝ)) (by positivity : 0 < 2 * s ^ 2)
                (by nlinarith : 2 * s ^ 2 ≤ 2 * 1 ^ 2)
              rw [neg_div, neg_div]; linarith) (gaussReg_summable zero_lt_one)
      · calc C1 / c0 ≤ K_reg := le_max_left _ _
          _ = K_reg * 1 := (mul_one _).symm
          _ ≤ K_reg * Real.exp (Real.pi ^ 2 * s ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (Real.one_le_exp (by positivity)) hKreg_pos.le
    · push Not at hs1
      refine ⟨Real.sqrt (2 * Real.pi) * s * Real.exp (-(Real.pi ^ 2 * s ^ 2 / 2)),
        Real.sqrt (2 * Real.pi) * s * C2, by positivity, fun θ => ⟨(regGen_gaussReg_pos hs θ).2.1, ?_⟩, ?_⟩
      · have hle0 : (regGen (gaussReg s) θ).re ≤ ∑' q : ℤ, gaussReg s q :=
          (Complex.re_le_norm _).trans (norm_regGen_le (gaussReg_nonneg s) (gaussReg_summable hs) θ)
        have h0_eq : (∑' q : ℤ, gaussReg s q) =
            Real.sqrt (2 * Real.pi) * s * ∑' m : ℤ, Real.exp (-(s ^ 2 / 2) * (0 + 2 * Real.pi * (m : ℝ)) ^ 2) := by
          have h := regGen_gaussReg hs 0
          unfold regGen at h
          simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
            ← Complex.ofReal_tsum] at h
          exact Complex.ofReal_injective h
        rw [h0_eq] at hle0
        refine hle0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hsum_s : Summable (fun m : ℤ => Real.exp (-(s ^ 2 / 2) * (0 + 2 * Real.pi * (m : ℝ)) ^ 2)) :=
          (summable_exp_neg_mul_int_sq (by positivity : 0 < 2 * Real.pi ^ 2 * s ^ 2)).congr fun m => by
            congr 1; ring
        refine hsum_s.tsum_le_tsum (fun m => Real.exp_le_exp.mpr ?_) hsum_theta1
        have hs2 : 1 ≤ s ^ 2 := by nlinarith
        nlinarith [sq_nonneg (m : ℝ), sq_nonneg Real.pi]
      · have hne : Real.sqrt (2 * Real.pi) * s ≠ 0 := by positivity
        rw [mul_div_mul_left _ _ hne, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  -- Prove `∫_{I0} exp(x cos t) R_{σ x}(γ - t) H t / ∫_{I0} exp(x cos t) R_{σ x}(γ - t) → H 0`
  -- for bounded continuous `H`!
  have hconc : ∀ {H : ℝ → ℂ}, Continuous H → ∀ {M : ℝ}, 0 ≤ M → (∀ t, ‖H t‖ ≤ M) →
      Tendsto (fun x : ℝ =>
        (∫ t in Set.Ioc (-Real.pi) Real.pi,
            (Real.exp (x * Real.cos t) : ℂ) * regGen (gaussReg (σ x)) (γ - t) * H t) /
        (∫ t in Set.Ioc (-Real.pi) Real.pi,
            (Real.exp (x * Real.cos t) : ℂ) * regGen (gaussReg (σ x)) (γ - t)))
        atTop (𝓝 (H 0)) := by
    intro H hH_cont M hM_nn hH_bd
    let I0 : Set ℝ := Set.Ioc (-Real.pi) Real.pi
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := 0)) (ε / 2) (by linarith)
    let δ : ℝ := min (Real.pi / 2) (δ1 / 2)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    have hδ_lt_pi : δ < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
    have hgap_pos : 0 < 1 - Real.cos δ := by
      have : Real.cos δ < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ_pos.le, hδ_lt_pi.le⟩ hδ_pos
      rw [Real.cos_zero] at this; linarith
    obtain ⟨δ2, hδ2_pos, hδ2⟩ :=
      Metric.continuousAt_iff.mp (Real.continuous_cos.continuousAt (x := 0)) ((1 - Real.cos δ) / 4) (by linarith)
    let δ' : ℝ := min δ (δ2 / 2)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
    have hδ'_le : δ' ≤ δ := min_le_left _ _
    let K_tail : ℝ := (2 * M) * (Real.pi / δ') * K_reg
    have hKtail_nn : 0 ≤ K_tail := by positivity
    have hev_ratio : ∀ᶠ x : ℝ in atTop,
        (Real.pi ^ 2 / 2) * ((σ x) ^ 2 / x) ≤ (1 / 4) * (1 - Real.cos δ) := by
      have ht0 : Tendsto (fun x : ℝ => (Real.pi ^ 2 / 2) * ((σ x) ^ 2 / x)) atTop (𝓝 0) := by
        simpa using hscale.const_mul (Real.pi ^ 2 / 2)
      exact ht0.eventually (Iic_mem_nhds (by linarith))
    have hev_exp : ∀ᶠ x : ℝ in atTop,
        K_tail * Real.exp (-(x * ((1 / 2) * (1 - Real.cos δ)))) < ε / 2 := by
      have hto0 : Tendsto (fun x : ℝ => K_tail * Real.exp (-(x * ((1 / 2) * (1 - Real.cos δ))))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ => x * ((1 / 2) * (1 - Real.cos δ))) atTop atTop :=
          tendsto_id.atTop_mul_const (by linarith)
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul K_tail
      exact hto0.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp ((eventually_gt_atTop (0 : ℝ)).and (hev_ratio.and hev_exp))
    refine ⟨X0, fun x hx => ?_⟩
    obtain ⟨hx_pos, hσ_small, hexp_lt⟩ := hX0 x hx
    obtain ⟨clo, chi, hclo_pos, hreg_bd, hchi_clo⟩ := hreg_bounds (hσ_pos x)
    let w : ℝ → ℝ := fun t => Real.exp (x * Real.cos t) * (regGen (gaussReg (σ x)) (γ - t)).re
    have hw_cont : Continuous w :=
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Complex.continuous_re.comp ((continuous_regGen (gaussReg_nonneg _) (gaussReg_summable (hσ_pos x))).comp
          (continuous_const.sub continuous_id)))
    have hw_eqC : ∀ t, (Real.exp (x * Real.cos t) : ℂ) * regGen (gaussReg (σ x)) (γ - t) = (w t : ℂ) := fun t => by
      have him := (regGen_gaussReg_pos (hσ_pos x) (γ - t)).1
      have hreC : regGen (gaussReg (σ x)) (γ - t) = ((regGen (gaussReg (σ x)) (γ - t)).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      dsimp only [w]; rw [Complex.ofReal_mul]; congr 1
    have hw_pos : ∀ t, 0 < w t := fun t => mul_pos (Real.exp_pos _) (lt_of_lt_of_le hclo_pos (hreg_bd (γ - t)).1)
    have hw_int : IntegrableOn w I0 volume := hw_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hwC_int : IntegrableOn (fun t => (w t : ℂ)) I0 volume :=
      Complex.ofRealCLM.integrable_comp hw_int
    have hwH_int : IntegrableOn (fun t => (w t : ℂ) * H t) I0 volume :=
      ((Complex.continuous_ofReal.comp hw_cont).mul hH_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    simp_rw [hw_eqC]
    let DenR : ℝ := ∫ t in I0, w t
    let B' : Set ℝ := Set.Icc (-δ') δ'
    have hB'_sub : B' ⊆ I0 := fun t ht => ⟨by linarith [ht.1, hδ'_le, hδ_lt_pi], by linarith [ht.2, hδ'_le, hδ_lt_pi]⟩
    have hDenR_lb : (2 * δ') * clo * Real.exp (x * (1 - (1 - Real.cos δ) / 4)) ≤ DenR := by
      have h1 : ∫ _ in B', clo * Real.exp (x * (1 - (1 - Real.cos δ) / 4)) ≤ ∫ t in B', w t := by
        refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
          (hw_int.mono_set hB'_sub) measurableSet_Icc fun t ht => ?_
        have hdist : dist t 0 < δ2 := by
          rw [Real.dist_eq, sub_zero]
          have : |t| ≤ δ' := abs_le.mpr ⟨ht.1, ht.2⟩
          exact lt_of_le_of_lt this (lt_of_le_of_lt (min_le_right _ _) (by linarith))
        have hcos_near := hδ2 hdist
        rw [Real.dist_eq, Real.cos_zero] at hcos_near
        have hcos_lb : 1 - (1 - Real.cos δ) / 4 ≤ Real.cos t := by linarith [(abs_le.mp hcos_near.le).1]
        dsimp only [w]
        rw [mul_comm clo]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_lb hx_pos.le))
          (hreg_bd (γ - t)).1 hclo_pos.le (Real.exp_pos _).le
      have h2 : ∫ t in B', w t ≤ DenR :=
        setIntegral_mono_set hw_int (Filter.Eventually.of_forall fun t => (hw_pos t).le)
          (Filter.Eventually.of_forall hB'_sub)
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)] at h1
      linarith
    have hDenR_pos : 0 < DenR := lt_of_lt_of_le (by positivity) hDenR_lb
    let B : Set ℝ := Set.Ioo (-δ) δ
    have hSB_ub : ∫ t in I0 \ B, w t ≤ (2 * Real.pi) * chi * Real.exp (x * Real.cos δ) := by
      have h1 : ∫ t in I0 \ B, w t ≤ ∫ _ in I0 \ B, chi * Real.exp (x * Real.cos δ) := by
        refine setIntegral_mono_on (hw_int.mono_set Set.sdiff_subset)
          (integrableOn_const (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
            (measure_mono Set.sdiff_subset)))
          (measurableSet_Ioc.diff isOpen_Ioo.measurableSet) fun t ht => ?_
        have habs_ge : δ ≤ |t| := by
          by_contra hlt; push Not at hlt
          exact ht.2 (abs_lt.mp hlt)
        have habs_le : |t| ≤ Real.pi := abs_le.mpr ⟨ht.1.1.le, ht.1.2⟩
        have hcos_le : Real.cos t ≤ Real.cos δ := by
          rw [← Real.cos_abs t]
          rcases eq_or_lt_of_le habs_ge with heq | hlt
          · rw [heq]
          · exact (Real.strictAntiOn_cos ⟨hδ_pos.le, hδ_lt_pi.le⟩ ⟨hδ_pos.le.trans habs_ge, habs_le⟩ hlt).le
        dsimp only [w]
        rw [mul_comm]
        exact mul_le_mul (hreg_bd (γ - t)).2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcos_le hx_pos.le))
          (Real.exp_pos _).le (hclo_pos.le.trans ((hreg_bd (γ - t)).1.trans (hreg_bd (γ - t)).2))
      have h2 : ∫ _ in I0 \ B, chi * Real.exp (x * Real.cos δ) ≤ ∫ _ in I0, chi * Real.exp (x * Real.cos δ) :=
        setIntegral_mono_set (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (Filter.Eventually.of_forall fun _ => mul_nonneg (hclo_pos.le.trans ((hreg_bd 0).1.trans (hreg_bd 0).2)) (Real.exp_pos _).le)
          (Filter.Eventually.of_forall fun _ h => h.1)
      have hconst : ∫ _ in I0, chi * Real.exp (x * Real.cos δ) = (2 * Real.pi) * chi * Real.exp (x * Real.cos δ) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
        ring
      linarith
    have hDenC_eq : (∫ t in I0, (w t : ℂ)) = (DenR : ℂ) := integral_ofReal
    have hDenC_ne : (∫ t in I0, (w t : ℂ)) ≠ 0 := by rw [hDenC_eq]; exact_mod_cast hDenR_pos.ne'
    rw [dist_eq_norm, div_sub' hDenC_ne, norm_div, hDenC_eq, Complex.norm_real, Real.norm_of_nonneg hDenR_pos.le]
    have hnum_sub : (∫ t in I0, (w t : ℂ) * H t) - (DenR : ℂ) * H 0 =
        ∫ t in I0, (w t : ℂ) * (H t - H 0) := by
      rw [← hDenC_eq, ← MeasureTheory.integral_mul_const,
        ← MeasureTheory.integral_sub hwH_int (hwC_int.mul_const (H 0))]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => by ring
    have hdiff_int : IntegrableOn (fun t => (w t : ℂ) * (H t - H 0)) I0 volume :=
      (hwH_int.sub (hwC_int.mul_const (H 0))).congr_fun (fun t _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioc
    have hI0_split : I0 = (I0 ∩ B) ∪ (I0 \ B) := by ext t; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hI0_disj : Disjoint (I0 ∩ B) (I0 \ B) := by rw [Set.disjoint_left]; intro t h1 h2; exact h2.2 h1.2
    have hI0_int_split : (∫ t in I0, (w t : ℂ) * (H t - H 0)) =
        (∫ t in I0 ∩ B, (w t : ℂ) * (H t - H 0)) + (∫ t in I0 \ B, (w t : ℂ) * (H t - H 0)) := by
      conv_lhs => rw [hI0_split]
      exact MeasureTheory.setIntegral_union hI0_disj (measurableSet_Ioc.diff isOpen_Ioo.measurableSet)
        (hdiff_int.mono_set Set.inter_subset_left) (hdiff_int.mono_set Set.sdiff_subset)
    have hnear_bd : ‖∫ t in I0 ∩ B, (w t : ℂ) * (H t - H 0)‖ ≤ (ε / 2) * DenR := by
      calc ‖∫ t in I0 ∩ B, (w t : ℂ) * (H t - H 0)‖
          ≤ ∫ t in I0 ∩ B, ‖(w t : ℂ) * (H t - H 0)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in I0 ∩ B, (ε / 2) * w t := by
            refine setIntegral_mono_on (hdiff_int.mono_set Set.inter_subset_left).norm
              ((hw_int.mono_set Set.inter_subset_left).const_mul _)
              (measurableSet_Ioc.inter isOpen_Ioo.measurableSet) fun t ht => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos t).le, mul_comm]
            have hdist : dist t 0 < δ1 := by
              rw [Real.dist_eq, sub_zero]
              have : |t| < δ := abs_lt.mpr ht.2
              exact lt_of_lt_of_le this ((min_le_right _ _).trans (by linarith))
            have hH_le : ‖H t - H 0‖ ≤ ε / 2 := by rw [← dist_eq_norm]; exact (hδ1 hdist).le
            exact mul_le_mul_of_nonneg_right hH_le (hw_pos t).le
        _ ≤ ∫ t in I0, (ε / 2) * w t :=
            setIntegral_mono_set (hw_int.const_mul _)
              (Filter.Eventually.of_forall fun t => mul_nonneg (by linarith) (hw_pos t).le)
              (Filter.Eventually.of_forall fun _ h => h.1)
        _ = (ε / 2) * DenR := MeasureTheory.integral_const_mul _ _
    have hfar_bd : ‖∫ t in I0 \ B, (w t : ℂ) * (H t - H 0)‖ ≤ (2 * M) * ∫ t in I0 \ B, w t := by
      calc ‖∫ t in I0 \ B, (w t : ℂ) * (H t - H 0)‖
          ≤ ∫ t in I0 \ B, ‖(w t : ℂ) * (H t - H 0)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in I0 \ B, (2 * M) * w t := by
            refine setIntegral_mono_on (hdiff_int.mono_set Set.sdiff_subset).norm
              ((hw_int.mono_set Set.sdiff_subset).const_mul _)
              (measurableSet_Ioc.diff isOpen_Ioo.measurableSet) fun t _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_pos t).le, mul_comm]
            exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hH_bd t, hH_bd 0])) (hw_pos t).le
        _ = (2 * M) * ∫ t in I0 \ B, w t := MeasureTheory.integral_const_mul _ _
    have hrat_ub : ((2 * M) * ∫ t in I0 \ B, w t) / DenR ≤ K_tail * Real.exp (-(x * ((1 / 2) * (1 - Real.cos δ)))) := by
      have hchi_nn : 0 ≤ chi := hclo_pos.le.trans ((hreg_bd 0).1.trans (hreg_bd 0).2)
      calc ((2 * M) * ∫ t in I0 \ B, w t) / DenR
          ≤ ((2 * M) * ((2 * Real.pi) * chi * Real.exp (x * Real.cos δ))) /
              ((2 * δ') * clo * Real.exp (x * (1 - (1 - Real.cos δ) / 4))) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hSB_ub (by linarith)) (by positivity) hDenR_lb
        _ = ((2 * M) * (Real.pi / δ') * (chi / clo)) * Real.exp (-(x * ((3 / 4) * (1 - Real.cos δ)))) := by
            rw [show x * Real.cos δ = x * (1 - (1 - Real.cos δ) / 4) + -(x * ((3 / 4) * (1 - Real.cos δ))) by ring,
              Real.exp_add]
            have hene : Real.exp (x * (1 - (1 - Real.cos δ) / 4)) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hδ'_pos.ne', hclo_pos.ne', hene]
        _ ≤ ((2 * M) * (Real.pi / δ') * (K_reg * Real.exp (Real.pi ^ 2 * (σ x) ^ 2 / 2))) *
              Real.exp (-(x * ((3 / 4) * (1 - Real.cos δ)))) := by
            gcongr
        _ = K_tail * (Real.exp (Real.pi ^ 2 * (σ x) ^ 2 / 2) * Real.exp (-(x * ((3 / 4) * (1 - Real.cos δ))))) := by
            dsimp only [K_tail]; ring
        _ = K_tail * Real.exp (Real.pi ^ 2 * (σ x) ^ 2 / 2 - x * ((3 / 4) * (1 - Real.cos δ))) := by
            rw [← Real.exp_add]; apply congrArg (K_tail * Real.exp ·); ring
        _ ≤ K_tail * Real.exp (-(x * ((1 / 2) * (1 - Real.cos δ)))) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hKtail_nn
            have hmul := mul_le_mul_of_nonneg_left hσ_small hx_pos.le
            have hrew : x * ((Real.pi ^ 2 / 2) * ((σ x) ^ 2 / x)) = Real.pi ^ 2 * (σ x) ^ 2 / 2 := by
              field_simp [hx_pos.ne']
            rw [hrew] at hmul; linarith
    rw [hnum_sub, hI0_int_split]
    have htri := norm_add_le (∫ t in I0 ∩ B, (w t : ℂ) * (H t - H 0)) (∫ t in I0 \ B, (w t : ℂ) * (H t - H 0))
    have hdiv_le : ‖(∫ t in I0 ∩ B, (w t : ℂ) * (H t - H 0)) + (∫ t in I0 \ B, (w t : ℂ) * (H t - H 0))‖ / DenR ≤
        ((ε / 2) * DenR + (2 * M) * ∫ t in I0 \ B, w t) / DenR :=
      div_le_div_of_nonneg_right (htri.trans (add_le_add hnear_bd hfar_bd)) hDenR_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hDenR_pos.ne'] at hdiv_le
    linarith
  have hnum := hconc (continuous_localGen hu) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hu)
  have hden := hconc (continuous_localGen hv) (tsum_nonneg fun _ => norm_nonneg _) (norm_localGen_le hv)
  rw [localGen_zero u] at hnum
  rw [localGen_zero v] at hden
  have hq := hnum.div hden hv0
  refine hq.congr fun x => ?_
  dsimp only [Pi.div_apply]
  unfold besselExpReg
  rw [besselNumReg_eq_integral x γ (gaussReg_nonneg _) (gaussReg_summable (hσ_pos x)) hu,
    besselNumReg_eq_integral x γ (gaussReg_nonneg _) (gaussReg_summable (hσ_pos x)) hv,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hpi_ne : (1 / (2 * (Real.pi : ℂ))) ≠ 0 :=
    div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  rw [mul_div_mul_left _ _ hpi_ne]
  have hW_pos : 0 < ∫ t in Set.Ioc (-Real.pi) Real.pi,
      Real.exp (x * Real.cos t) * (regGen (gaussReg (σ x)) (γ - t)).re := by
    obtain ⟨clo, _, hclo_pos, hreg_bd, _⟩ := hreg_bounds (hσ_pos x)
    have hcont : Continuous (fun t : ℝ => Real.exp (x * Real.cos t) * (regGen (gaussReg (σ x)) (γ - t)).re) :=
      (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
        (Complex.continuous_re.comp ((continuous_regGen (gaussReg_nonneg _) (gaussReg_summable (hσ_pos x))).comp
          (continuous_const.sub continuous_id)))
    have hint : IntegrableOn (fun t : ℝ => Real.exp (x * Real.cos t) * (regGen (gaussReg (σ x)) (γ - t)).re)
        (Set.Ioc (-Real.pi) Real.pi) volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hlb : ∫ _ in Set.Ioc (-Real.pi) Real.pi, Real.exp (-|x|) * clo ≤
        ∫ t in Set.Ioc (-Real.pi) Real.pi, Real.exp (x * Real.cos t) * (regGen (gaussReg (σ x)) (γ - t)).re := by
      refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        hint measurableSet_Ioc fun t _ => ?_
      have hxcos : -|x| ≤ x * Real.cos t := by
        have h := neg_abs_le (x * Real.cos t)
        rw [abs_mul] at h
        linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg x)]
      exact mul_le_mul (Real.exp_le_exp.mpr hxcos) (hreg_bd (γ - t)).1 hclo_pos.le (Real.exp_pos _).le
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hlb
    have hpos_lhs : 0 < (Real.pi - -Real.pi) * (Real.exp (-|x|) * clo) := by
      have : 0 < Real.pi - -Real.pi := by linarith [Real.pi_pos]
      positivity
    linarith
  have hWC_ne : (∫ t in Set.Ioc (-Real.pi) Real.pi,
      (Real.exp (x * Real.cos t) : ℂ) * regGen (gaussReg (σ x)) (γ - t)) ≠ 0 := by
    have heq : (∫ t in Set.Ioc (-Real.pi) Real.pi,
          (Real.exp (x * Real.cos t) : ℂ) * regGen (gaussReg (σ x)) (γ - t)) =
        ((∫ t in Set.Ioc (-Real.pi) Real.pi,
          Real.exp (x * Real.cos t) * (regGen (gaussReg (σ x)) (γ - t)).re : ℝ) : ℂ) := by
      refine (setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_).trans integral_ofReal
      have him := (regGen_gaussReg_pos (hσ_pos x) (γ - t)).1
      have hreC : regGen (gaussReg (σ x)) (γ - t) = ((regGen (gaussReg (σ x)) (γ - t)).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      rw [hreC]
      exact (Complex.ofReal_mul _ _).symm
    rw [heq]; exact_mod_cast hW_pos.ne'
  rw [div_div_div_cancel_right₀ hWC_ne]

/-! ## Section 6: Headline Literature Provenance Records -/

/-- Headline provenance record linking `part1a_lattice_tendsto` to `Ai:2024cnp#EQ-01`
(partial formalization in the 2D compact `U(1)` Gaussian/Villain lattice model; not 4D QCD). -/
def part1_lattice_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_182.part1a_lattice_tendsto"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 154
    lineEnd := 160
    latexLabel := some "partition:function:sectors"
  }
  assumptions := []
  validityLimits := []
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `part1a_bessel_tendsto` to `Ai:2024cnp#EQ-13`
(partial formalization in the modified Bessel convolution model; not 4D QCD). -/
def part1_bessel_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_182.part1a_bessel_tendsto"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 634
    lineEnd := 638
    latexLabel := some "exp:val:local"
  }
  assumptions := [
    "Ai:2024cnp#ASSUMP-02",
    "Ai:2024cnp#ASSUMP-03",
    "Ai:2024cnp#ASSUMP-04",
    "Ai:2024cnp#ASSUMP-05"
  ]
  validityLimits := [
    "Ai:2024cnp#LIMIT-04",
    "Ai:2024cnp#LIMIT-05"
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `part3_sharp_odd_rational_oscillates_bessel` to
`Ai:2020ptm#EQ-04` (partial formalization in the modified Bessel convolution model; not 4D QCD). -/
def part3_sharp_oscillation_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_182.part3_sharp_odd_rational_oscillates_bessel"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1193
    lineEnd := 1201
    latexLabel := some "correlation:effective"
  }
  assumptions := [
    "Ai:2020ptm#ASSUMP-01",
    "Ai:2020ptm#ASSUMP-02",
    "Ai:2020ptm#ASSUMP-03",
    "Ai:2020ptm#ASSUMP-04"
  ]
  validityLimits := [
    "Ai:2020ptm#LIMIT-01",
    "Ai:2020ptm#LIMIT-02"
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

/-- Headline provenance record linking `part4_bessel_gauss_noncut_finite` to
`Ai:2020ptm#EQ-14` (partial formalization in the modified Bessel convolution model; not 4D QCD). -/
def part4_gaussian_scaling_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_182.part4_bessel_gauss_noncut_finite"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1944
    lineEnd := 1955
    latexLabel := some "exp:val:local"
  }
  assumptions := [
    "Ai:2020ptm#ASSUMP-03",
    "Ai:2020ptm#ASSUMP-05",
    "Ai:2020ptm#ASSUMP-06"
  ]
  validityLimits := [
    "Ai:2020ptm#LIMIT-02",
    "Ai:2020ptm#LIMIT-03"
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_182

namespace LeanHEP.Topics.StrongCP.Extensions.T001_182.MaximalExponent

noncomputable section

open Filter Topology Set

/-! ## Regularity of the maximal exponent at the branch cut

The local ratio in Ai:2020ptm, `CPlimits.tex` L1944–1955 (EQ-14), motivates the modified
Bessel model above. Here the object of study is the real exponent at angle π. Its maximum
is defined independently of the sector sequences used in the normalized observable. -/

/-- Left saddle in the two-maximizer regime, extended by π outside that interval. -/
def leftSaddle (a : ℝ) : ℝ :=
  if h : 0 < a ∧ a < 1 then
    (existsUnique_besselSaddle_pi_of_lt_one h.1 h.2).exists.choose
  else Real.pi

theorem leftSaddle_spec {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    leftSaddle a ∈ Ioo 0 Real.pi ∧
    Real.sin (leftSaddle a) = a * (Real.pi - leftSaddle a) ∧
    (∀ x ∈ Ioo 0 Real.pi, Real.sin x = a * (Real.pi - x) → x = leftSaddle a) ∧
    ∀ x ∈ Iic Real.pi, x ≠ leftSaddle a →
      phiBessel a Real.pi x < phiBessel a Real.pi (leftSaddle a) := by
  simpa only [leftSaddle, dite_eq_left (And.intro ha0 ha1)] using
    (existsUnique_besselSaddle_pi_of_lt_one ha0 ha1).exists.choose_spec

theorem leftSaddle_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    leftSaddle a ∈ Ioo 0 Real.pi := (leftSaddle_spec ha0 ha1).1

theorem leftSaddle_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.sin (leftSaddle a) = a * (Real.pi - leftSaddle a) := (leftSaddle_spec ha0 ha1).2.1

theorem leftSaddle_max {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ s ∈ Iic Real.pi, s ≠ leftSaddle a →
      phiBessel a Real.pi s < phiBessel a Real.pi (leftSaddle a) :=
  (leftSaddle_spec ha0 ha1).2.2.2

theorem leftSaddle_eq_pi {a : ℝ} (ha : 1 ≤ a) : leftSaddle a = Real.pi := by
  simp [leftSaddle, not_lt.mpr ha]

theorem leftSaddle_tendsto_one : Tendsto leftSaddle (𝓝[<] 1) (𝓝 Real.pi) :=
  (besselSaddle_pi_endpoint_limits leftSaddle_mem leftSaddle_eq).2

/-- Value of the exponent at the selected saddle. -/
def maximumValue (a : ℝ) : ℝ := phiBessel a Real.pi (leftSaddle a)

theorem maximumValue_eq_of_ge_one {a : ℝ} (ha : 1 ≤ a) : maximumValue a = -1 := by
  simp [maximumValue, leftSaddle_eq_pi ha, phiBessel]

/-- On the open branch the saddle is locally the inverse of `x ↦ sin x / (π - x)`. -/
theorem differentiableAt_leftSaddle {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    DifferentiableAt ℝ leftSaddle a := by
  let t := leftSaddle a
  let f := fun x : ℝ => Real.sin x / (Real.pi - x)
  have ht : t ∈ Ioo 0 Real.pi := leftSaddle_mem ha0 ha1
  have hd : 0 < Real.pi - t := sub_pos.mpr ht.2
  have hfa : f t = a := (div_eq_iff hd.ne').2 (leftSaddle_eq ha0 ha1)
  obtain ⟨c, hc, hsec⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos ht.2
    Real.continuous_sin.continuousOn (fun x _ => Real.hasDerivAt_sin x)
  rw [Real.sin_pi, zero_sub, eq_div_iff hd.ne'] at hsec
  have hcos := Real.strictAntiOn_cos (show t ∈ Icc 0 Real.pi from ⟨ht.1.le, ht.2.le⟩)
    (show c ∈ Icc 0 Real.pi from ⟨ht.1.le.trans hc.1.le, hc.2.le⟩) hc.1
  let d := (Real.cos t * (Real.pi - t) - Real.sin t * (-1)) / (Real.pi - t)^2
  have hdpos : 0 < d := by
    apply div_pos _ (sq_pos_of_pos hd)
    linarith [mul_lt_mul_of_pos_right hcos hd]
  have hder : HasStrictDerivAt f d t :=
    (Real.hasStrictDerivAt_sin t).fun_div ((hasStrictDerivAt_id t).const_sub Real.pi) hd.ne'
  have hinv : ∀ᶠ x in 𝓝 t, leftSaddle (f x) = x := by
    have hfmem : ∀ᶠ x in 𝓝 t, f x ∈ Ioo 0 1 :=
      hder.hasDerivAt.continuousAt (isOpen_Ioo.mem_nhds (hfa ▸ And.intro ha0 ha1))
    filter_upwards [isOpen_Ioo.mem_nhds ht, hfmem] with x hx hfx
    exact ((leftSaddle_spec hfx.1 hfx.2).2.2.1 x hx
      ((div_eq_iff (sub_ne_zero.mpr hx.2.ne')).1 (rfl : Real.sin x / (Real.pi - x) = f x))).symm
  rw [← hfa]
  exact (hder.to_local_left_inverse hdpos.ne' hinv).hasDerivAt.differentiableAt

/-- In the derivative of the maximum, stationarity cancels the derivative of the saddle. -/
theorem hasDerivAt_maximumValue {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt maximumValue (-((Real.pi - leftSaddle a)^2) / 2) a := by
  have ht := (differentiableAt_leftSaddle ha0 ha1).hasDerivAt
  have hc := ht.cos.sub (((hasDerivAt_id a).div_const 2).mul ((ht.sub_const Real.pi).pow 2))
  convert hc using 1
  · ext x
    simp [maximumValue, phiBessel]
  · dsimp
    rw [leftSaddle_eq ha0 ha1]
    ring

/-- The nonzero solution of the sine equation has squared displacement
asymptotic to six times the distance to the critical parameter. -/
theorem tendsto_displacement_sq_div (p : ℝ → ℝ)
    (hpos : ∀ a, 0 < a → a < 1 → 0 < p a)
    (hsin : ∀ a, 0 < a → a < 1 → Real.sin (p a) = a * p a)
    (hp : Tendsto p (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun a => (p a)^2 / (1 - a)) (𝓝[<] 1) (𝓝 6) := by
  have ha₀ : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num))
  have ha₁ : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 := self_mem_nhdsWithin
  have hsmall := hp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have herror : Tendsto (fun a => (p a)^2 / 100) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hp.pow 2).div_const 100
  have hlim : Tendsto (fun a => (1 - a) / (p a)^2) (𝓝[<] 1) (𝓝 (1 / 6 : ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [ha₀, ha₁, hsmall, herror.eventually (gt_mem_nhds hε)] with a ha ha' hx hxε
    have h := hpos a ha ha'
    have hb := Real.sin_bound (x := p a) (by simpa only [abs_of_pos h] using le_of_lt hx)
    rw [abs_of_pos h, hsin a ha ha'] at hb
    have heq : (1 - a) / (p a)^2 - 1 / 6 =
        -(a * p a - (p a - (p a)^3 / 6)) / (p a)^3 := by
      field_simp [h.ne']
      ring
    rw [Real.dist_eq, heq, abs_div, abs_neg, abs_of_pos (pow_pos h 3)]
    apply lt_of_le_of_lt _ hxε
    apply (div_le_iff₀ (pow_pos h 3)).mpr
    convert hb using 1
    ring
  simpa [inv_div] using hlim.inv₀ (by norm_num : (1 / 6 : ℝ) ≠ 0)

/-- At the endpoint of a constant branch, the derivative extends continuously by zero.
If the squared amplitude vanishes with limiting ratio six, the derivative has unequal
one-sided slopes at the endpoint. -/
theorem critical_gluing {f p : ℝ → ℝ} (hc : ContinuousAt f 1)
    (hl : ∀ a, 0 < a → a < 1 → HasDerivAt f (-(p a) ^ 2 / 2) a)
    (hr : ∀ a, 1 ≤ a → f a = f 1) (hp : Tendsto p (𝓝[<] 1) (𝓝 0))
    (hratio : Tendsto (fun a => (p a) ^ 2 / (1 - a)) (𝓝[<] 1) (𝓝 6)) :
    HasDerivAt f 0 1 ∧ ContinuousAt (deriv f) 1 ∧
    Tendsto (slope (deriv f) 1) (𝓝[<] 1) (𝓝 3) ∧
    Tendsto (slope (deriv f) 1) (𝓝[>] 1) (𝓝 0) ∧
    ¬ DifferentiableAt ℝ (deriv f) 1 := by
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hleft : deriv f =ᶠ[𝓝[<] 1] fun a => -(p a) ^ 2 / 2 := by
    filter_upwards [hI] with a ha using (hl a ha.1 ha.2).deriv
  have hlim : Tendsto (deriv f) (𝓝[<] 1) (𝓝 0) := by
    apply Tendsto.congr' hleft.symm
    simpa using ((hp.pow 2).neg.div_const 2)
  have hright : deriv f =ᶠ[𝓝[>] 1] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : 1 < a := ha
    apply HasDerivAt.deriv
    apply (hasDerivAt_const a (f 1)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha'] with b hb using hr b hb.le
  have hd : HasDerivAt f 0 1 := by
    have hL : HasDerivWithinAt f 0 (Iic 1) 1 :=
      hasDerivWithinAt_Iic_of_tendsto_deriv
        (fun a (ha : a ∈ Ioo 0 1) => (hl a ha.1 ha.2).differentiableAt.differentiableWithinAt)
        hc.continuousWithinAt hI hlim
    have hR : HasDerivWithinAt f 0 (Ici 1) 1 :=
      (hasDerivAt_const (1 : ℝ) (f 1)).hasDerivWithinAt.congr hr rfl
    simpa using hL.union hR
  have hcont : ContinuousAt (deriv f) 1 := by
    rw [continuousAt_iff_punctured_nhds, hd.deriv, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    exact ⟨hlim, tendsto_const_nhds.congr' hright.symm⟩
  have hsl : Tendsto (slope (deriv f) 1) (𝓝[<] 1) (𝓝 3) := by
    have h := hratio.div_const 2
    norm_num at h
    apply h.congr'
    filter_upwards [hleft] with a ha
    rw [slope_fun_def_field]
    dsimp only
    rw [ha, hd.deriv, sub_zero, show a - 1 = -(1 - a) by ring]
    simp only [div_neg, neg_div, neg_neg]
    ring
  have hsr : Tendsto (slope (deriv f) 1) (𝓝[>] 1) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hright] with a ha
    simp [slope_fun_def_field, ha, hd.deriv]
  refine ⟨hd, hcont, hsl, hsr, ?_⟩
  intro h₂
  obtain ⟨hL, hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp h₂.hasDerivAt
  have h₃₀ := (tendsto_nhds_unique hsl hL).trans (tendsto_nhds_unique hR hsr)
  norm_num at h₃₀

/-- For each positive parameter, the selected saddle attains the supremum of the exponent
over the whole real line. -/
theorem maximumValue_eq_iSup {a : ℝ} (ha : 0 < a) :
    maximumValue a = ⨆ t : ℝ, phiBessel a Real.pi t := by
  apply Eq.symm
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro t
    by_cases h : a < 1
    · have hleft (s : ℝ) (hs : s ≤ Real.pi) : phiBessel a Real.pi s ≤ maximumValue a := by
        rcases eq_or_ne s (leftSaddle a) with rfl | hne
        · exact le_rfl
        · exact (leftSaddle_max ha h s hs hne).le
      rcases le_total t Real.pi with ht | ht
      · exact hleft t ht
      · have href : phiBessel a Real.pi (2 * Real.pi - t) = phiBessel a Real.pi t := by
          unfold phiBessel
          rw [Real.cos_two_pi_sub]
          ring
        rw [← href]
        exact hleft _ (by linarith)
    · rw [maximumValue, leftSaddle_eq_pi (le_of_not_gt h)]
      rcases eq_or_ne t Real.pi with rfl | hne
      · exact le_rfl
      · exact (besselSaddle_pi_unique_of_ge_one (le_of_not_gt h) hne).le
  · intro b hb
    exact ⟨leftSaddle a, hb⟩

/-- At the critical parameter the maximal exponent has continuous first derivative.
The left and right slopes of this derivative tend to three and zero, respectively. -/
theorem maximumValue_critical_regularity :
    HasDerivAt maximumValue 0 1 ∧ ContinuousAt (deriv maximumValue) 1 ∧
    Tendsto (slope (deriv maximumValue) 1) (𝓝[<] 1) (𝓝 3) ∧
    Tendsto (slope (deriv maximumValue) 1) (𝓝[>] 1) (𝓝 0) ∧
    ¬ DifferentiableAt ℝ (deriv maximumValue) 1 := by
  have ht : ContinuousAt leftSaddle 1 := by
    rw [continuousAt_iff_punctured_nhds, leftSaddle_eq_pi (le_refl 1),
      ← nhdsLT_sup_nhdsGT, tendsto_sup]
    refine ⟨leftSaddle_tendsto_one, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with a ha using (leftSaddle_eq_pi (le_of_lt ha)).symm
  have hc : ContinuousAt maximumValue 1 := by
    unfold maximumValue phiBessel
    fun_prop
  let p := fun a => Real.pi - leftSaddle a
  have hp : Tendsto p (𝓝[<] 1) (𝓝 0) := by
    simpa [p] using (tendsto_const_nhds (x := Real.pi)).sub leftSaddle_tendsto_one
  apply critical_gluing (p := p) hc
  · exact fun a ha ha' => hasDerivAt_maximumValue ha ha'
  · intro a ha
    rw [maximumValue_eq_of_ge_one ha, maximumValue_eq_of_ge_one (le_refl 1)]
  · exact hp
  · apply tendsto_displacement_sq_div p _ _ hp
    · exact fun a ha ha' => sub_pos.mpr (leftSaddle_mem ha ha').2
    · intro a ha ha'
      simpa only [p, Real.sin_pi_sub] using leftSaddle_eq ha ha'

/-- The regulator model extends the setting of Ai:2020ptm#EQ-14. The regularity result
concerns its real maximal exponent at angle π. -/
def maximumValue_critical_regularity_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-14"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_182.MaximalExponent.maximumValue_critical_regularity"
  kind := .equation
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1944
    lineEnd := 1955
    latexLabel := some "exp:val:local"
  }
  assumptions := [
    "Ai:2020ptm#ASSUMP-03",
    "Ai:2020ptm#ASSUMP-05",
    "Ai:2020ptm#ASSUMP-06"
  ]
  validityLimits := [
    "Ai:2020ptm#LIMIT-02",
    "Ai:2020ptm#LIMIT-03"
  ]
  signedBy := {
    github := "arossia94"
    model := "gpt-6.2-astra"
    reasoningEffort := .ultra
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_182.MaximalExponent
