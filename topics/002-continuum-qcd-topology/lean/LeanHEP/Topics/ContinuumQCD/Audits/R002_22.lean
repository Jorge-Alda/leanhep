/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_22

/-!
# R002-22: Certification witness for T002-22 (zero-free radius scaling for i.i.d. charges)

Audits `LeanHEP.Topics.ContinuumQCD.Extensions.T002_22` (`T002_22.lean`):
1. `fair_sign_concrete_n2_witness`: evaluates `n = 2` independent fair signs
   (`totalCharge 2 (signCharge 1)` on `productLaw fairSignLaw 2`) explicitly, proving
   `A₂ := ∫ x, |totalCharge 2 (signCharge 1) x| ∂(productLaw fairSignLaw 2) = 1`, T002-10 radius
   `1 / (A₂ + 1) = 1 / 2 < π / 2`, and exact nearest real zero distance
   `zeroDistance = ENNReal.ofReal (π / 2)` (vs `ENNReal.ofReal (π / 4)` and T002-10 radius
   `1 / 3 < π / 4` for `signCharge 2`, instantiating `sign_zeroDistance_comparison` and
   `fairSign_abs_moment`).
2. `biased_sign_empty_real_zeros_witness` (with helper lemmas `biasedSign_tilt_eq` and
   `biasedSign_tilt_ne_zero`): constructs the biased two-point probability law
   `biasedSignLaw := (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true`
   on `Bool` with `signCharge 1` (nonzero mean `1 / 2`, first absolute moment `1`), proving:
   - exact one-copy tilt `tilt biasedSignLaw (signCharge 1) t = (Real.cos t : ℂ) + (1 / 2 : ℂ) * Complex.I * (Real.sin t : ℂ)`,
     which never vanishes on `ℝ` (`biasedSign_tilt_ne_zero`);
   - for every `n : ℕ` with `n ≠ 0`, `product_radius_comparison` pinches the T002-10 radius
     `1 / (A + 1)` to `1 / ((n : ℝ) + 1) ≤ 1 / (A + 1) ≤ 1 / ((n : ℝ) * (1 / 2 : ℝ) + 1)`
     while `zeroDistance = ⊤` (empty real zero set).
3. `constant_charge_and_n0_necessity_witness`: for the constant charge `fun _ => (1 : ℝ)` on
   `fairSignLaw`, proves for every `n : ℕ` with `n ≠ 0` that the product first absolute moment
   equals `(n : ℝ)`, the T002-10 radius equals `1 / ((n : ℝ) + 1)`, and `zeroDistance = ⊤`,
   and also proves that for `signCharge 1` at `n = 0`,
   `zeroDistance (tilt (productLaw fairSignLaw 0) (totalCharge 0 (signCharge 1))) ≠ zeroDistance (tilt fairSignLaw (signCharge 1))`
   (confirming `hn : n ≠ 0` is non-redundant in `product_zeroDistance`).
4. `absMoment_sqrt_bounds_impossible_below_v_sq`: proves via Cauchy–Schwarz on any
   probability space that for `1 ≤ n`, `B < v ^ 2`, and `g` with `g ^ 2` and `g ^ 4` integrable,
   `∫ g ^ 2 = n * v` and `∫ g ^ 4 ≤ (n : ℝ) ^ 2 * B` are contradictory (`False`), delineating
   the vacuity regime `0 ≤ B < v ^ 2` of `T002_22.absMoment_sqrt_bounds`.
5. `non_measurable_bochner_junk_witness`: on `(Bool, ⊥)` with `@Measure.dirac Bool ⊥ true`
   and `q b := if b then (1 : ℝ) else 0`, proves `IsProbabilityMeasure μ`,
   `¬ AEStronglyMeasurable (fun b => Complex.exp (Complex.I * (Real.pi : ℂ) * (q b : ℂ))) μ`,
   `tilt μ q Real.pi = 0`, and `tilt (productLaw μ 2) (totalCharge 2 q) Real.pi = 0` —
   confirming why `T002_22`'s public summary restricts the tilt statements to bounded measurable
   charges (whereas `product_tilt` and `product_zero_set` omit measurability hypotheses in Lean
   and in their own docstrings).

- **Reviewed Task:** `T002-22`
- **Signed-By:** `@Jorge-Alda` | `model: gemini-4-neon` | `effort: xhigh`
-/

set_option autoImplicit false

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_22

open MeasureTheory Set
open LeanHEP.Topics.ContinuumQCD.Extensions.T002_22
open scoped ENNReal BigOperators

/-! ## 1. Exact `n = 2` evaluation for independent vs rescaled fair signs -/

lemma productLaw_fairSign_two_integral (f : (Fin 2 → Bool) → ℝ) :
    (∫ x, f x ∂(productLaw fairSignLaw 2)) =
      (1 / 4 : ℝ) *
        (f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true]) := by
  let e : (Bool × (Fin 1 → Bool)) ≃ᵐ (Fin 2 → Bool) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => Bool) 0).symm
  have hmp : MeasurePreserving e (fairSignLaw.prod (productLaw fairSignLaw 1))
      (productLaw fairSignLaw 2) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 2 => fairSignLaw) 0).symm
  have h1 :
      (∫ x, f x ∂(productLaw fairSignLaw 2)) =
        ∫ p : Bool × (Fin 1 → Bool), f (e p) ∂(fairSignLaw.prod (productLaw fairSignLaw 1)) := by
    rw [← hmp.integral_comp']
  have hf_int : Integrable (fun p : Bool × (Fin 1 → Bool) => f (e p))
      (fairSignLaw.prod (productLaw fairSignLaw 1)) :=
    Integrable.of_finite
  rw [h1, integral_prod _ hf_int]
  have hinner (a : Bool) :
      (∫ y : Fin 1 → Bool, f (e (a, y)) ∂(productLaw fairSignLaw 1)) =
        (1 / 2 : ℝ) * (f ![a, false] + f ![a, true]) := by
    let e1 : Bool ≃ᵐ (Fin 1 → Bool) :=
      (MeasurableEquiv.funUnique (Fin 1) Bool).symm
    have hmp1 : MeasurePreserving e1 fairSignLaw (productLaw fairSignLaw 1) :=
      (measurePreserving_funUnique (α := Fin 1) fairSignLaw).symm
    rw [← hmp1.integral_comp']
    have hval (b : Bool) : e (a, e1 b) = ![a, b] := by
      funext i
      fin_cases i <;> rfl
    simp_rw [hval]
    have hint1 : Integrable (fun b : Bool => f ![a, b]) ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
      (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
    have hint2 : Integrable (fun b : Bool => f ![a, b]) ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
      (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
    unfold fairSignLaw
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
    ring
  simp_rw [hinner]
  have hintA : Integrable (fun a : Bool => (1 / 2 : ℝ) * (f ![a, false] + f ![a, true]))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  have hintB : Integrable (fun a : Bool => (1 / 2 : ℝ) * (f ![a, false] + f ![a, true]))
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac enorm_lt_top).smul_measure (by norm_num)
  unfold fairSignLaw
  rw [integral_add_measure hintA hintB, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

/-- Concrete `n = 2` non-vacuity and exact-evaluation comparison witness for `T002_22`:
for two independent fair signs, `E|S_2| = 1`, giving T002-10 radius `1 / 2 < π / 2`
while the exact nearest real zero distance is `ENNReal.ofReal (π / 2)`; for a single
fair sign rescaled by `2` (with `E|signCharge 2| = 2` via `fairSign_abs_moment`), the
T002-10 radius is `1 / 3 < π / 4` and the exact nearest real zero distance is
`ENNReal.ofReal (π / 4)`. -/
theorem fair_sign_concrete_n2_witness :
    let A₂ := ∫ x, |totalCharge 2 (signCharge 1) x| ∂(productLaw fairSignLaw 2)
    A₂ = 1 ∧
    1 / (A₂ + 1) = (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) < Real.pi / 2 ∧
    zeroDistance (tilt (productLaw fairSignLaw 2) (totalCharge 2 (signCharge 1))) =
      ENNReal.ofReal (Real.pi / 2) ∧
    1 / ((∫ b, |signCharge (2 : ℝ) b| ∂fairSignLaw) + 1) = (1 / 3 : ℝ) ∧
    (1 / 3 : ℝ) < Real.pi / 4 ∧
    zeroDistance (tilt fairSignLaw (signCharge (2 : ℝ))) =
      ENNReal.ofReal (Real.pi / 4) := by
  intro A₂
  have hA2 : A₂ = 1 := by
    change (∫ x, |totalCharge 2 (signCharge 1) x| ∂(productLaw fairSignLaw 2)) = 1
    rw [productLaw_fairSign_two_integral]
    simp [totalCharge, Fin.sum_univ_two, signCharge]
    norm_num
  have hrad2 : 1 / (A₂ + 1) = (1 / 2 : ℝ) := by
    rw [hA2]
    norm_num
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hlt1 : (1 / 2 : ℝ) < Real.pi / 2 := by linarith
  have hlt2 : (1 / 3 : ℝ) < Real.pi / 4 := by linarith
  obtain ⟨hzdI, hzdR⟩ := sign_zeroDistance_comparison (n := 2) (by decide)
  have hrescaled_rad :
      1 / ((∫ b, |signCharge (2 : ℝ) b| ∂fairSignLaw) + 1) = (1 / 3 : ℝ) := by
    rw [fairSign_abs_moment]
    norm_num
  have hzdR' : zeroDistance (tilt fairSignLaw (signCharge (2 : ℝ))) =
      ENNReal.ofReal (Real.pi / 4) := by
    have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at hzdR
    exact hzdR
  exact ⟨hA2, hrad2, hlt1, hzdI, hrescaled_rad, hlt2, hzdR'⟩

/-! ## 2. Biased sign law: exact `Θ(1/n)` T002-10 radius with empty real zero set (`zeroDistance = ⊤`) -/

/-- Biased two-point probability measure `(3 / 4) δ_true + (1 / 4) δ_false` on `Bool`. -/
noncomputable def biasedSignLaw : Measure Bool :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true

lemma biasedSignLaw_isProbabilityMeasure : IsProbabilityMeasure biasedSignLaw := by
  refine ⟨?_⟩
  simp only [biasedSignLaw, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  rw [← ENNReal.add_div]
  have h4 : (1 : ℝ≥0∞) + 3 = 4 := by norm_num
  rw [h4, ENNReal.div_self (by norm_num) (by norm_num)]

lemma biasedSignLaw_integral_real (f : Bool → ℝ) :
    (∫ b, f b ∂biasedSignLaw) = (1 / 4 : ℝ) * f false + (3 / 4 : ℝ) * f true := by
  have h1 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac enorm_lt_top).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have h2 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac enorm_lt_top).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  unfold biasedSignLaw
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [smul_eq_mul]
  have hc1 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
  have hc2 : ((3 / 4 : ℝ≥0∞)).toReal = (3 / 4 : ℝ) := by norm_num
  rw [hc1, hc2]

lemma biasedSignLaw_integral_complex (f : Bool → ℂ) :
    (∫ b, f b ∂biasedSignLaw) = (1 / 4 : ℂ) * f false + (3 / 4 : ℂ) * f true := by
  have h1 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac enorm_lt_top).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have h2 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac enorm_lt_top).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  unfold biasedSignLaw
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  have hc1 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by norm_num
  have hc2 : ((3 / 4 : ℝ≥0∞)).toReal = (3 / 4 : ℝ) := by norm_num
  rw [hc1, hc2]
  simp only [Complex.real_smul]
  push_cast
  ring

lemma biasedSign_tilt_eq (t : ℝ) :
    tilt biasedSignLaw (signCharge 1) t =
      (Real.cos t : ℂ) + (1 / 2 : ℂ) * Complex.I * (Real.sin t : ℂ) := by
  unfold tilt
  rw [biasedSignLaw_integral_complex]
  simp only [signCharge, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one,
    mul_neg, mul_one]
  have hpos : Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hneg : Complex.exp (-(Complex.I * (t : ℂ))) = (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    have hrewrite : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hrewrite, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [hpos, hneg]
  ring

lemma biasedSign_tilt_ne_zero (t : ℝ) : tilt biasedSignLaw (signCharge 1) t ≠ 0 := by
  rw [biasedSign_tilt_eq]
  intro h
  have hhalf_re : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
  have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
  have hre : Real.cos t = 0 := by
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re, hhalf_im, mul_zero, sub_zero, zero_mul,
      add_zero] at hr
    exact hr
  have him : (1 / 2 : ℝ) * Real.sin t = 0 := by
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im, hhalf_re, hhalf_im,
      mul_zero, add_zero, zero_add, mul_one, sub_zero] at hi
    exact hi
  have hsin : Real.sin t = 0 := by linarith
  have h1 := Real.sin_sq_add_cos_sq t
  rw [hsin, hre] at h1
  norm_num at h1

/-- Nonzero-mean and empty-real-zero-set witness for `T002_22`:
under `biasedSignLaw := (1/4) δ_false + (3/4) δ_true` with `signCharge 1`, the one-copy
mean is `1/2` and the one-copy absolute moment is `1`; for every `n ≥ 1`, `product_radius_comparison`
pinches the T002-10 radius `1 / (A_n + 1)` to `[1 / (n + 1), 1 / (n / 2 + 1)]`, while the
true real zero set is empty (`zeroDistance = ⊤`). -/
theorem biased_sign_empty_real_zeros_witness (n : ℕ) (hn : n ≠ 0) :
    letI : IsProbabilityMeasure biasedSignLaw := biasedSignLaw_isProbabilityMeasure
    let ν := productLaw biasedSignLaw n
    let A := ∫ x, |totalCharge n (signCharge 1) x| ∂ν
    (∫ b, signCharge 1 b ∂biasedSignLaw) = (1 / 2 : ℝ) ∧
    (∫ b, |signCharge 1 b| ∂biasedSignLaw) = 1 ∧
    1 / ((n : ℝ) + 1) ≤ 1 / (A + 1) ∧
    1 / (A + 1) ≤ 1 / ((n : ℝ) * (1 / 2 : ℝ) + 1) ∧
    zeroDistance (tilt ν (totalCharge n (signCharge 1))) = ⊤ := by
  letI : IsProbabilityMeasure biasedSignLaw := biasedSignLaw_isProbabilityMeasure
  intro ν A
  have hmean : (∫ b, signCharge 1 b ∂biasedSignLaw) = (1 / 2 : ℝ) := by
    rw [biasedSignLaw_integral_real]
    simp [signCharge]
    norm_num
  have habs : (∫ b, |signCharge 1 b| ∂biasedSignLaw) = 1 := by
    rw [biasedSignLaw_integral_real]
    simp [signCharge]
    norm_num
  have hint : Integrable (signCharge 1) biasedSignLaw := Integrable.of_finite
  obtain ⟨hlo, hhi, _, hzd⟩ := product_radius_comparison (μ := biasedSignLaw) hint hn
  have hlo' : 1 / ((n : ℝ) + 1) ≤ 1 / (A + 1) := by
    rw [habs, mul_one] at hlo
    exact hlo
  have hhi' : 1 / (A + 1) ≤ 1 / ((n : ℝ) * (1 / 2 : ℝ) + 1) := by
    have habs_mean : |(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
    rw [hmean, habs_mean] at hhi
    exact hhi
  have hzd_top : zeroDistance (tilt biasedSignLaw (signCharge 1)) = ⊤ := by
    unfold zeroDistance
    haveI : IsEmpty {t : ℝ // tilt biasedSignLaw (signCharge 1) t = 0} :=
      ⟨fun t => biasedSign_tilt_ne_zero t.1 t.2⟩
    exact iInf_of_empty _
  exact ⟨hmean, habs, hlo', hhi', hzd.trans hzd_top⟩

/-! ## 3. Constant charge (`Θ(1/n)` radius, `zeroDistance = ⊤`) and `n = 0` necessity -/

/-- For the constant unit charge `fun _ => (1 : ℝ)` on `fairSignLaw`, for every `n ≥ 1`
(`hn : n ≠ 0`) the product first absolute moment equals `(n : ℝ)`, the T002-10 radius
equals `1 / ((n : ℝ) + 1)`, and `zeroDistance = ⊤`. In addition, for `signCharge 1`,
`zeroDistance (tilt (productLaw fairSignLaw 0) (totalCharge 0 (signCharge 1))) ≠ zeroDistance (tilt fairSignLaw (signCharge 1))`
(proved via `empty_product_zeroDistance` (`= ⊤`) and `sign_zeroDistance_comparison`
(`= ENNReal.ofReal (π / 2)`)), confirming that `hn : n ≠ 0` in `product_zeroDistance` is
non-redundant. -/
theorem constant_charge_and_n0_necessity_witness (n : ℕ) (hn : n ≠ 0) :
    let ν := productLaw fairSignLaw n
    (∫ x, |totalCharge n (fun _ : Bool => (1 : ℝ)) x| ∂ν) = (n : ℝ) ∧
    1 / ((∫ x, |totalCharge n (fun _ : Bool => (1 : ℝ)) x| ∂ν) + 1) = 1 / ((n : ℝ) + 1) ∧
    zeroDistance (tilt ν (totalCharge n (fun _ : Bool => (1 : ℝ)))) = ⊤ ∧
    zeroDistance (tilt (productLaw fairSignLaw 0) (totalCharge 0 (signCharge 1))) ≠
      zeroDistance (tilt fairSignLaw (signCharge 1)) := by
  intro ν
  have hconst_int : (∫ x, |totalCharge n (fun _ : Bool => (1 : ℝ)) x| ∂ν) = (n : ℝ) := by
    have hfun : (fun x : Fin n → Bool => |totalCharge n (fun _ : Bool => (1 : ℝ)) x|) =
        fun _ => (n : ℝ) := by
      funext x
      simp [totalCharge]
    rw [hfun, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hrad : 1 / ((∫ x, |totalCharge n (fun _ : Bool => (1 : ℝ)) x| ∂ν) + 1) =
      1 / ((n : ℝ) + 1) := by
    rw [hconst_int]
  have hzd_const : zeroDistance (tilt ν (totalCharge n (fun _ : Bool => (1 : ℝ)))) = ⊤ := by
    rw [product_zeroDistance fairSignLaw (fun _ => (1 : ℝ)) hn]
    unfold zeroDistance
    have hne (t : ℝ) : tilt fairSignLaw (fun _ => (1 : ℝ)) t ≠ 0 := by
      have ht : tilt fairSignLaw (fun _ => (1 : ℝ)) t = Complex.exp (Complex.I * (t : ℂ)) := by
        unfold tilt
        simp only [Complex.ofReal_one, mul_one, integral_const, probReal_univ, one_smul]
      rw [ht]
      exact Complex.exp_ne_zero _
    haveI : IsEmpty {t : ℝ // tilt fairSignLaw (fun _ => (1 : ℝ)) t = 0} :=
      ⟨fun t => hne t.1 t.2⟩
    exact iInf_of_empty _
  have hn0 :
      zeroDistance (tilt (productLaw fairSignLaw 0) (totalCharge 0 (signCharge 1))) ≠
        zeroDistance (tilt fairSignLaw (signCharge 1)) := by
    rw [empty_product_zeroDistance fairSignLaw (signCharge 1)]
    have h1 := (sign_zeroDistance_comparison (n := 1) one_pos).1
    have h1' : zeroDistance (tilt fairSignLaw (signCharge 1)) = ENNReal.ofReal (Real.pi / 2) := by
      rw [← product_zeroDistance fairSignLaw (signCharge 1) one_ne_zero]
      exact h1
    rw [h1']
    exact ENNReal.top_ne_ofReal
  exact ⟨hconst_int, hrad, hzd_const, hn0⟩

/-! ## 4. Vacuity regime (`B < v ^ 2`) of `T002_22.absMoment_sqrt_bounds` -/

/-- By Cauchy–Schwarz on a probability space (`(∫ g^2)^2 ≤ ∫ g^4`), for any `1 ≤ n`,
integrable `g ^ 2` and `g ^ 4`, `hm₂ : ∫ g ^ 2 = n * v`, and `hm₄ : ∫ g ^ 4 ≤ (n : ℝ) ^ 2 * B`,
having `B < v ^ 2` yields `False`. Hence `T002_22.absMoment_sqrt_bounds` is vacuous whenever
`0 ≤ B < v ^ 2`. -/
theorem absMoment_sqrt_bounds_impossible_below_v_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {v B : ℝ} (hBv : B < v ^ 2)
    (h₂ : Integrable (fun x => g x ^ 2) μ)
    (h₄ : Integrable (fun x => g x ^ 4) μ)
    (hm₂ : ∫ x, g x ^ 2 ∂μ = n * v)
    (hm₄ : ∫ x, g x ^ 4 ∂μ ≤ (n : ℝ) ^ 2 * B) :
    False := by
  have hpoint (x : α) : 0 ≤ (g x ^ 2 - (n : ℝ) * v) ^ 2 := sq_nonneg _
  have hexpand (x : α) :
      (g x ^ 2 - (n : ℝ) * v) ^ 2 =
        g x ^ 4 - 2 * ((n : ℝ) * v) * g x ^ 2 + ((n : ℝ) * v) ^ 2 := by
    ring
  have hint_diff :
      Integrable (fun x => g x ^ 4 - 2 * ((n : ℝ) * v) * g x ^ 2) μ :=
    h₄.sub (h₂.const_mul _)
  have hint_full :
      Integrable (fun x => (g x ^ 2 - (n : ℝ) * v) ^ 2) μ := by
    simp_rw [hexpand]
    exact hint_diff.add (integrable_const _)
  have hnonneg : 0 ≤ ∫ x, (g x ^ 2 - (n : ℝ) * v) ^ 2 ∂μ := integral_nonneg hpoint
  simp_rw [hexpand] at hnonneg
  rw [integral_add hint_diff (integrable_const _), integral_sub h₄ (h₂.const_mul _),
    integral_const_mul, hm₂, integral_const, smul_eq_mul, probReal_univ, one_mul] at hnonneg
  have hcs : ((n : ℝ) * v) ^ 2 ≤ ∫ x, g x ^ 4 ∂μ := by linarith
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hstrict : (n : ℝ) ^ 2 * B < (n : ℝ) ^ 2 * v ^ 2 :=
    mul_lt_mul_of_pos_left hBv (sq_pos_of_pos hnr)
  nlinarith

/-! ## 5. Non-measurable Bochner-junk boundary probe on `tilt` / `product_tilt` -/

/-- On `Bool` with the trivial measurable space `⊥` and `μ := @Measure.dirac Bool ⊥ true`
(a probability measure for which no singleton `{b}` has measure `0`), the charge
`q b := if b then (1 : ℝ) else 0` fails `AEStronglyMeasurable` for `b ↦ exp(I * π * q b)`,
so Mathlib's Bochner integral returns `0`: `tilt μ q Real.pi = 0` and
`tilt (productLaw μ 2) (totalCharge 2 q) Real.pi = 0` (via `product_tilt`). This confirms why
`T002_22`'s public summary restricts the tilt statements to bounded measurable charges (and why
`T002_22.lean`'s moment-scaling docstrings require bounded measurable charges, even though
`product_tilt` and `product_zero_set` omit measurability hypotheses in Lean and in their own
docstrings). -/
theorem non_measurable_bochner_junk_witness :
    letI : MeasurableSpace Bool := ⊥
    let μ : Measure Bool := Measure.dirac true
    let q : Bool → ℝ := fun b => if b then 1 else 0
    IsProbabilityMeasure μ ∧
    ¬ AEStronglyMeasurable (fun b => Complex.exp (Complex.I * (Real.pi : ℂ) * (q b : ℂ))) μ ∧
    tilt μ q Real.pi = 0 ∧
    tilt (productLaw μ 2) (totalCharge 2 q) Real.pi = 0 := by
  letI : MeasurableSpace Bool := ⊥
  let μ : Measure Bool := Measure.dirac true
  let q : Bool → ℝ := fun b => if b then 1 else 0
  haveI hprob : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
  have hnotmeas :
      ¬ AEStronglyMeasurable (fun b => Complex.exp (Complex.I * (Real.pi : ℂ) * (q b : ℂ))) μ := by
    intro h
    rcases h with ⟨g, hg, hfg⟩
    have hg_const : g true = g false := by
      have hpre : MeasurableSet (g ⁻¹' {g true}) :=
        hg.measurable (measurableSet_singleton (g true))
      have hbot : g ⁻¹' {g true} = ∅ ∨ g ⁻¹' {g true} = Set.univ :=
        MeasurableSpace.measurableSet_bot_iff.mp hpre
      rcases hbot with hemp | huniv
      · have hmem : true ∈ (∅ : Set Bool) := hemp ▸ Set.mem_singleton (g true)
        exact hmem.elim
      · have hmem : false ∈ g ⁻¹' {g true} := huniv.symm ▸ Set.mem_univ false
        exact (Set.mem_singleton_iff.mp hmem).symm
    have hae_eq : ∀ b : Bool,
        Complex.exp (Complex.I * (Real.pi : ℂ) * (q b : ℂ)) = g b := by
      intro b
      by_contra hne
      have hnull : μ {x : Bool | Complex.exp (Complex.I * (Real.pi : ℂ) * (q x : ℂ)) ≠ g x} = 0 :=
        ae_iff.mp hfg
      have hsub : ({b} : Set Bool) ⊆
          {x : Bool | Complex.exp (Complex.I * (Real.pi : ℂ) * (q x : ℂ)) ≠ g x} := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact hne
      have hb0 : μ {b} = 0 := measure_mono_null hsub hnull
      obtain ⟨t, hbt, htmeas, ht0⟩ := exists_measurable_superset_of_null hb0
      rcases MeasurableSpace.measurableSet_bot_iff.mp htmeas with rfl | rfl
      · exact (hbt (Set.mem_singleton b)).elim
      · have huniv1 : μ Set.univ = 1 := measure_univ
        rw [ht0] at huniv1
        exact zero_ne_one huniv1
    have htrue := hae_eq true
    have hfalse := hae_eq false
    have heq : Complex.exp (Complex.I * (Real.pi : ℂ) * (q true : ℂ)) =
        Complex.exp (Complex.I * (Real.pi : ℂ) * (q false : ℂ)) := by
      rw [htrue, hfalse, hg_const]
    have hval_true : Complex.exp (Complex.I * (Real.pi : ℂ) * (q true : ℂ)) = -1 := by
      simp [q, mul_comm Complex.I (Real.pi : ℂ)]
    have hval_false : Complex.exp (Complex.I * (Real.pi : ℂ) * (q false : ℂ)) = 1 := by
      simp [q]
    rw [hval_true, hval_false] at heq
    norm_num at heq
  have htilt0 : tilt μ q Real.pi = 0 := by
    unfold tilt
    exact integral_undef (fun hint => hnotmeas hint.aestronglyMeasurable)
  have hprod0 : tilt (productLaw μ 2) (totalCharge 2 q) Real.pi = 0 := by
    rw [product_tilt, htilt0]
    norm_num
  exact ⟨hprob, hnotmeas, htilt0, hprod0⟩

def reviewSources : LeanProvenance where
  localDecl := ``fair_sign_concrete_n2_witness
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side }
  ]
  signedBy := {
    github := "Jorge-Alda"
    model := "gemini-4-neon"
    reasoningEffort := .xhigh
  }

run_cmd do
  for source in reviewSources.sources do checkSource source

end LeanHEP.Topics.ContinuumQCD.Audits.R002_22
