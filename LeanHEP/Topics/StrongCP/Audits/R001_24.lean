/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_24

/-!
# Blind Adversarial Audit Witness for `R001-24` (Reviewing `T001-24`)

Certifies `LeanHEP.Topics.StrongCP.RotorPoisson.FixedCutoff` (`T001-24`) by proving:
1. **`r001_24_nonvacuity_dichotomy`**: Concrete non-vacuity of both branches of the fixed-cutoff
   `β → ∞` dichotomy at `N = 1, m = 1, s = 0`:
   - At `t = 0` (`θ = 0`), `phaseWindowSum 0 1 = 3 ≠ 0` and `susceptibility 1 1 0 0 → 0`.
   - At `t = 1/3` (`p = 1, q = 3, k = 0`), `phaseWindowSum (2π/3) 1 = 0`, `Z 1 0 1 0 (1/3) β ≠ 0`
     eventually, `moment1`, `moment2`, `shifted`, and `coefficient` are all nonzero, the explicit
     asymptotic slope is `3 / (4π^4)`, and `‖susceptibility‖ → +∞`.
2. **`r001_24_nonzero_shift_complex_slope`**: At `N = 1, m = 1, s = 1/2, t = 1/3`, the exact
   leading coefficient has strictly negative real part and nonzero imaginary part, witnessing that
   the asymptotic slope is genuinely complex for `s ≠ 0` (justifying norm divergence rather than
   positive real divergence).
3. **`r001_24_zero_mass_degeneracy`**: At `N = 1, m = 0, s = 0, t = 1/3`, the denominator
   `Z 1 0 0 0 (1/3) β` vanishes identically for every `β : ℝ`, so `susceptibility 1 0 0 (1/3) β = 0`
   identically via Lean's `a / 0 = 0`, proving `hm : m ≠ 0` is essential.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_24

open Complex Filter Topology
open LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.RotorPoisson
open LeanHEP.Topics.StrongCP.RotorPoisson.FixedCutoff

noncomputable section

lemma sectorWindow_one :
    sectorWindow 1 = ({(-1 : ℤ), 0, 1} : Finset ℤ) := by
  ext k
  simp only [sectorWindow, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

lemma phaseWindowSum_zero_one :
    phaseWindowSum 0 1 = 3 := by
  rw [phaseWindowSum, sectorWindow_one, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num

lemma phaseExp_two_pi_div_three_add_inv :
    phaseExp (2 * Real.pi / 3) + (phaseExp (2 * Real.pi / 3))⁻¹ = -1 := by
  have h0 : phaseWindowSum (2 * Real.pi / 3) 1 = 0 := by
    have h := (phaseWindowSum_odd_rat_eq_zero_iff (1 : ℤ) (q := 3)
      ⟨1, rfl⟩ (by decide) (by decide) 1).mpr ⟨0, by norm_num⟩
    simpa using h
  rw [phaseWindowSum_eq_zpow, sectorWindow_one, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h0
  simp only [zpow_neg_one, zpow_zero, zpow_one] at h0
  linear_combination h0

lemma moment1_two_pi_div_three_one :
    moment1 (2 * Real.pi / 3) 1 = I * (Real.sqrt 3 : ℂ) := by
  rw [moment1, sectorWindow_one, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, zero_add, one_mul, neg_mul,
    zpow_neg_one, zpow_one]
  have h1 : phaseExp (2 * Real.pi / 3) =
      Complex.cos (2 * Real.pi / 3 : ℂ) + Complex.sin (2 * Real.pi / 3 : ℂ) * I := by
    rw [phaseExp, mul_comm, Complex.exp_mul_I]
    push_cast
    rfl
  have h2 : (phaseExp (2 * Real.pi / 3))⁻¹ =
      Complex.cos (2 * Real.pi / 3 : ℂ) - Complex.sin (2 * Real.pi / 3 : ℂ) * I := by
    rw [phaseExp, ← Complex.exp_neg, show -(I * (2 * Real.pi / 3 : ℝ)) =
      (-(2 * Real.pi / 3 : ℂ)) * I by push_cast; ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  rw [h2, h1]
  have hsin : Complex.sin (2 * Real.pi / 3 : ℂ) = (Real.sqrt 3 / 2 : ℂ) := by
    have hr : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_three]
    exact_mod_cast hr
  rw [hsin]
  ring

lemma moment2_two_pi_div_three_one :
    moment2 (2 * Real.pi / 3) 1 = -1 := by
  rw [moment2, sectorWindow_one, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, neg_sq, one_pow, zero_pow (by decide : 2 ≠ 0),
    zero_mul, zero_add, one_mul, zpow_neg_one, zpow_one]
  rw [add_comm]
  exact phaseExp_two_pi_div_three_add_inv

/-- Concrete non-vacuity of both branches of the `T001-24` fixed-cutoff dichotomy at
`N = 1, m = 1, s = 0`. -/
theorem r001_24_nonvacuity_dichotomy :
    phaseWindowSum 0 1 = 3 ∧
      Tendsto (susceptibility 1 1 0 0) atTop (𝓝 0) ∧
      (∀ᶠ β in atTop, Z 1 0 1 0 (1 / 3) β ≠ 0) ∧
      coefficient 1 1 0 (2 * Real.pi / 3) = 3 / (4 * (Real.pi : ℂ) ^ 4) ∧
      Tendsto (fun β : ℝ => susceptibility 1 1 0 (1 / 3) β / (β : ℂ))
        atTop (𝓝 (3 / (4 * (Real.pi : ℂ) ^ 4))) ∧
      Tendsto (fun β : ℝ => ‖susceptibility 1 1 0 (1 / 3) β‖) atTop atTop := by
  have hm : (1 : ℝ) ≠ 0 := one_ne_zero
  have ht0 : Tendsto (susceptibility 1 1 0 0) atTop (𝓝 0) := by
    rw [tendsto_zero_iff 1 1 0 0 hm, mul_zero, phaseWindowSum_zero_one]
    norm_num
  have hev : ∀ᶠ β in atTop, Z 1 0 1 0 (1 / 3) β ≠ 0 :=
    eventually_denominator_ne_zero 1 1 0 (1 / 3) hm
  have hcoeff : coefficient 1 1 0 (2 * Real.pi / 3) = 3 / (4 * (Real.pi : ℂ) ^ 4) := by
    unfold coefficient shifted
    rw [moment1_two_pi_div_three_one, moment2_two_pi_div_three_one]
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    simp only [ofReal_zero, mul_zero, zero_mul, add_zero, ofReal_one, one_pow, mul_one,
      neg_sq, mul_pow, I_sq, hsq]
    ring
  have hodd := odd_rational_linear (1 : ℤ) (q := 3) ⟨1, rfl⟩ (by decide) (by decide)
    1 1 0 hm ⟨0, by norm_num⟩
  have hlin : Tendsto (fun β : ℝ => susceptibility 1 1 0 (1 / 3) β / (β : ℂ))
      atTop (𝓝 (3 / (4 * (Real.pi : ℂ) ^ 4))) := by
    have h := hodd.2.2.2.2
    simp only [Int.cast_one, Nat.cast_ofNat, mul_one] at h
    rwa [hcoeff] at h
  have hdiv : Tendsto (fun β : ℝ => ‖susceptibility 1 1 0 (1 / 3) β‖) atTop atTop := by
    have h := (odd_rational_iff (1 : ℤ) (q := 3) ⟨1, rfl⟩ (by decide) (by decide)
      1 1 0 hm).mpr ⟨0, by norm_num⟩
    simpa using h
  exact ⟨phaseWindowSum_zero_one, ht0, hev, hcoeff, hlin, hdiv⟩

/-- At nonzero shift `s = 1/2` on the `N = 1, θ = 2π/3` zero locus, the asymptotic linear
coefficient has strictly negative real part and nonzero imaginary part, certifying why
`T001-24` states norm divergence with a complex slope rather than positive real divergence. -/
theorem r001_24_nonzero_shift_complex_slope :
    (coefficient 1 1 (1 / 2) (2 * Real.pi / 3)).re < 0 ∧
      (coefficient 1 1 (1 / 2) (2 * Real.pi / 3)).im ≠ 0 := by
  have hcoeff : coefficient 1 1 (1 / 2) (2 * Real.pi / 3) =
      ((-3 : ℂ) + 3 * I * (Real.sqrt 3 : ℂ)) / (32 * (Real.pi : ℂ) ^ 4) := by
    unfold coefficient shifted
    rw [moment1_two_pi_div_three_one, moment2_two_pi_div_three_one]
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnum : -(I * (Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      rw [mul_pow, I_sq, hsq]; ring
    have hsh : (-1 + 2 * ((1 / 2 : ℝ) : ℂ) * (I * (Real.sqrt 3 : ℂ))) ^ 2 =
        -2 - 2 * I * (Real.sqrt 3 : ℂ) := by
      have hhalf : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; norm_num
      rw [hhalf, one_mul]
      linear_combination (I ^ 2) * hsq + (3 : ℂ) * I_sq
    rw [hnum, hsh]
    have hden1 : 4 * (Real.pi : ℂ) ^ 4 * ((1 : ℝ) : ℂ) ^ 2 * (-2 - 2 * I * (Real.sqrt 3 : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hpi)) (by simp)) ?_
      intro hz
      have hre := congrArg Complex.re hz
      simp at hre
    have hden2 : 32 * (Real.pi : ℂ) ^ 4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 4 hpi)
    rw [div_eq_div_iff hden1 hden2]
    push_cast
    linear_combination (24 * (Real.pi : ℂ) ^ 4 * I ^ 2) * hsq + (72 * (Real.pi : ℂ) ^ 4) * I_sq
  rw [hcoeff]
  have hpi4 : (0 : ℝ) < 32 * Real.pi ^ 4 := by positivity
  have hreal : (32 * (Real.pi : ℂ) ^ 4) = ((32 * Real.pi ^ 4 : ℝ) : ℂ) := by push_cast; rfl
  rw [hreal, Complex.div_ofReal_re, Complex.div_ofReal_im]
  constructor
  · have hnum : ((-3 : ℂ) + 3 * I * (Real.sqrt 3 : ℂ)).re = -3 := by simp
    rw [hnum]
    exact div_neg_of_neg_of_pos (by norm_num) hpi4
  · have hnum : ((-3 : ℂ) + 3 * I * (Real.sqrt 3 : ℂ)).im = 3 * Real.sqrt 3 := by simp
    rw [hnum]
    exact div_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr (by norm_num)))
      hpi4.ne'

/-- At `m = 0` on the `N = 1, θ = 2π/3` zero locus, `Z 1 0 0 0 (1/3) β = 0` for all `β`,
so `susceptibility 1 0 0 (1/3) β = 0` identically via Lean's `a / 0 = 0`, proving `hm : m ≠ 0`
is essential in `T001-24`. -/
theorem r001_24_zero_mass_degeneracy (β : ℝ) :
    Z 1 0 0 0 (1 / 3) β = 0 ∧ susceptibility 1 0 0 (1 / 3) β = 0 := by
  have h0 : phaseWindowSum (2 * Real.pi * (1 / 3)) 1 = 0 := by
    have h := (phaseWindowSum_odd_rat_eq_zero_iff (1 : ℤ) (q := 3)
      ⟨1, rfl⟩ (by decide) (by decide) 1).mpr ⟨0, by norm_num⟩
    convert h using 2
    push_cast
    ring
  have hZ : Z 1 0 0 0 (1 / 3) β = 0 := by
    unfold Z
    rw [mul_zero, zero_div, denominator_zero_damping]
    exact h0
  refine ⟨hZ, ?_⟩
  unfold susceptibility
  rw [hZ]
  simp only [div_zero, zero_pow (by decide : 2 ≠ 0), sub_self, zero_mul]

end

end LeanHEP.Topics.StrongCP.Audits.R001_24
