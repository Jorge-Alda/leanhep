/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_15
import LeanHEP.Topics.StrongCP.Extensions.T001_16
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The β-first limit on a fixed symmetric window (T001-24, ANOM-001-04)

Ai:2025quf (arXiv:2511.04216v1), `clearingcomment.tex:L161–164` gives the
finite-β motivation. The twisted, shifted finite sum here is an extension of
the model in T001-16, with θ = 2πt, real endpoint shift s and nonzero real m.
The exceptional twists do not include θ ∈ 2πℤ.

At a zero of the phase sum, the partition function has a simple zero as a
function of 1/β. Its first derivative determines the complex coefficient of
linear growth. Divergence is stated for the norm, without a sign assumption
on the real part.
-/

namespace LeanHEP.Topics.StrongCP.RotorPoisson.FixedCutoff

open Complex Filter
open scoped Topology
open PhaseFactorizedSectorModel OddRootOfUnityClassification

noncomputable section

/-- Finite moment numerator, with the normalization of T001-16. -/
def Z (N j : ℕ) (m s t β : ℝ) : ℂ :=
  cutoffMoment (sectorWindow N) j (2 * Real.pi * m / β) s t

/-- Connected susceptibility, including the factor 1/β. -/
def susceptibility (N : ℕ) (m s t β : ℝ) : ℂ :=
  (Z N 2 m s t β / Z N 0 m s t β - (Z N 1 m s t β / Z N 0 m s t β) ^ 2) *
    (β : ℂ)⁻¹

/-- The nonconstant part of the shifted quadratic moment at zero damping. -/
def shifted (N : ℕ) (s θ : ℝ) : ℂ :=
  moment2 θ N + 2 * (s : ℂ) * moment1 θ N

/-- Complex coefficient of β on the exceptional locus. -/
def coefficient (N : ℕ) (m s θ : ℝ) : ℂ :=
  -(moment1 θ N ^ 2) / (4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 * shifted N s θ ^ 2)

lemma weight_zero (s t : ℝ) (k : ℤ) :
    weight 0 s t k = phaseExp (2 * Real.pi * t) ^ k := by
  rw [weight, phaseExp_zpow]
  congr 1
  push_cast
  ring

lemma denominator_zero_damping (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 0 0 s t = phaseWindowSum (2 * Real.pi * t) N := by
  simp only [cutoffMoment, phaseWindowSum, pow_zero, one_mul, weight_zero, phaseExp_zpow]

lemma first_zero_damping (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 1 0 s t = moment1 (2 * Real.pi * t) N := by
  simp only [cutoffMoment, moment1, pow_one, weight_zero]

lemma second_zero_damping (N : ℕ) (s t : ℝ) :
    cutoffMoment (sectorWindow N) 2 0 s t = moment2 (2 * Real.pi * t) N := by
  simp only [cutoffMoment, moment2, weight_zero]

/-- At a zero, S₁/S₂ is purely imaginary. A real shift cannot cancel S₂. -/
lemma shifted_ne_zero {N : ℕ} {θ : ℝ} (s : ℝ) (h : phaseWindowSum θ N = 0) :
    shifted N s θ ≠ 0 := by
  have h₂ := moment2_ne_zero_of_phaseWindowSum_eq_zero h
  have hr : (shifted N s θ / moment2 θ N).re = 1 := by
    rw [shifted, add_div, div_self h₂, mul_div_assoc, moment1_div_moment2_eq_neg_I_tan h]
    generalize Real.tan (θ / 2) = u
    simp
  intro hz
  simp [hz] at hr

/-- Differentiate one weight in x = 1/β at x = 0. -/
lemma weight_deriv (m s t : ℝ) (k : ℤ) :
    HasDerivAt (fun x : ℝ => weight (2 * Real.pi * m * x) s t k)
      (-2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2 *
        weight 0 s t k) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * Real.pi * m)).ofReal_comp
  have hd := (((h.const_mul (-(Real.pi : ℂ))).mul_const (((k : ℂ) + (s : ℂ)) ^ 2)).add_const
    (2 * (Real.pi : ℂ) * I * (t : ℂ) * (k : ℂ))).cexp
  unfold weight
  convert hd using 1
  push_cast
  ring_nf

/-- At a phase zero the s² term in the derivative drops out. -/
lemma denominator_deriv (N : ℕ) (m s t : ℝ)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    HasDerivAt (fun x : ℝ => cutoffMoment (sectorWindow N) 0 (2 * Real.pi * m * x) s t)
      (-2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * shifted N s (2 * Real.pi * t)) 0 := by
  have hd := HasDerivAt.fun_sum (u := sectorWindow N) (fun k _ => weight_deriv m s t k)
  simp only [cutoffMoment, pow_zero, one_mul]
  convert hd using 1
  have h₀ := (denominator_zero_damping N s t).trans h
  rw [shifted, ← first_zero_damping N s t, ← second_zero_damping N s t]
  conv_lhs =>
    rhs
    rw [← add_zero (_ + _), ← mul_zero ((s : ℂ) ^ 2), ← h₀]
  simp only [cutoffMoment, pow_one, pow_zero, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The scaled denominator has a finite limit at every zero of the phase sum. -/
theorem scaled_denominator (N : ℕ) (m s t : ℝ)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => (β : ℂ) * Z N 0 m s t β) atTop
      (𝓝 (-2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * shifted N s (2 * Real.pi * t))) := by
  have hd := (denominator_deriv N m s t h).tendsto_slope_zero_right
  simpa only [Function.comp_def, zero_add, mul_zero, denominator_zero_damping, h, sub_zero,
    inv_inv, Complex.real_smul, Z, div_eq_mul_inv] using hd.comp tendsto_inv_atTop_nhdsGT_zero

lemma scaled_denominator_ne_zero {N : ℕ} {m θ : ℝ} (s : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum θ N = 0) :
    -2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * shifted N s θ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero))) (ofReal_ne_zero.mpr hm))
    (shifted_ne_zero s h)

/-- The finite-β quotients have a genuine denominator on a tail, even at phase zeros. -/
theorem eventually_denominator_ne_zero (N : ℕ) (m s t : ℝ) (hm : m ≠ 0) :
    ∀ᶠ β in atTop, Z N 0 m s t β ≠ 0 := by
  by_cases h : phaseWindowSum (2 * Real.pi * t) N = 0
  · have hd := (scaled_denominator N m s t h).eventually_ne (scaled_denominator_ne_zero s hm h)
    filter_upwards [hd] with β hβ
    exact right_ne_zero_of_mul hβ
  · exact (cutoffMoment_tendsto (sectorWindow N) 0 m s t).eventually_ne
      (by rw [denominator_zero_damping]; exact h)

lemma coefficient_ne_zero {N : ℕ} {m θ : ℝ} (s : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum θ N = 0) : coefficient N m s θ ≠ 0 := by
  have h₁ := moment1_ne_zero_of_phaseWindowSum_eq_zero h
  have h₂ := shifted_ne_zero s h
  unfold coefficient
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h₁))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.mpr hm))) (pow_ne_zero _ h₂))

/-- The β-normalized susceptibility tends to −S₁²/(4π⁴m²(S₂ + 2sS₁)²).
The second-moment term vanishes after scaling, leaving the square of the first. -/
theorem linear_limit (N : ℕ) (m s t : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => susceptibility N m s t β / (β : ℂ))
      atTop (𝓝 (coefficient N m s (2 * Real.pi * t))) := by
  have hd := scaled_denominator N m s t h
  have hne := scaled_denominator_ne_zero s hm h
  have hz (j : ℕ) : Tendsto (Z N j m s t) atTop
      (𝓝 (cutoffMoment (sectorWindow N) j 0 s t)) :=
    cutoffMoment_tendsto (sectorWindow N) j m s t
  have hinv : Tendsto (fun β : ℝ => (β : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hl := (((hz 2).div hd hne).mul hinv).sub (((hz 1).div hd hne).pow 2)
  rw [mul_zero, zero_sub, first_zero_damping, div_pow, ← neg_div,
    show (-2 * (Real.pi : ℂ) ^ 2 * (m : ℂ) * shifted N s (2 * Real.pi * t)) ^ 2 =
      4 * (Real.pi : ℂ) ^ 4 * (m : ℂ) ^ 2 * shifted N s (2 * Real.pi * t) ^ 2 by ring] at hl
  refine hl.congr' ?_
  filter_upwards with β
  simp only [Pi.div_apply, susceptibility, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Linear growth with a nonzero complex coefficient implies divergence in norm. -/
theorem norm_atTop (N : ℕ) (m s t : ℝ) (hm : m ≠ 0)
    (h : phaseWindowSum (2 * Real.pi * t) N = 0) :
    Tendsto (fun β : ℝ => ‖susceptibility N m s t β‖) atTop atTop := by
  have hc := norm_pos_iff.mpr (coefficient_ne_zero s hm h)
  have hl := (linear_limit N m s t hm h).norm
  refine (tendsto_id.atTop_mul_pos hc hl).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [id, norm_div, Complex.norm_real, Real.norm_of_nonneg hβ.le, mul_div_cancel₀ _ hβ.ne']

/-- Classification for all fixed symmetric windows and all twists θ = 2πt.
This is a statement about the finite sum, with no exchange of limits. -/
theorem tendsto_zero_iff (N : ℕ) (m s t : ℝ) (hm : m ≠ 0) :
    Tendsto (susceptibility N m s t) atTop (𝓝 0) ↔
      phaseWindowSum (2 * Real.pi * t) N ≠ 0 := by
  constructor
  · intro hl h
    exact not_tendsto_nhds_of_tendsto_atTop (norm_atTop N m s t hm h) _ hl.norm
  · intro h
    exact cutoff_connected_tendsto_zero (sectorWindow N) m s t
      (by rw [denominator_zero_damping]; exact h)

/-- Divergence in norm occurs precisely at the zeros of the phase sum. -/
theorem norm_atTop_iff (N : ℕ) (m s t : ℝ) (hm : m ≠ 0) :
    Tendsto (fun β : ℝ => ‖susceptibility N m s t β‖) atTop atTop ↔
      phaseWindowSum (2 * Real.pi * t) N = 0 := by
  refine ⟨fun hd => ?_, norm_atTop N m s t hm⟩
  by_contra h
  exact not_tendsto_nhds_of_tendsto_atTop hd _ ((tendsto_zero_iff N m s t hm).mpr h).norm

/-- For θ = 2πp/q in lowest terms with q odd and q ≥ 3, precisely the
cutoffs N ≡ (q−1)/2 mod q exhibit the exceptional growth. -/
theorem odd_rational_iff (p : ℤ) {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q)
    (hcop : Int.gcd p q = 1) (N : ℕ) (m s : ℝ) (hm : m ≠ 0) :
    Tendsto (fun β : ℝ => ‖susceptibility N m s ((p : ℝ) / q) β‖) atTop atTop ↔
      ∃ k : ℕ, N = q * k + (q - 1) / 2 := by
  rw [norm_atTop_iff N m s _ hm, ← mul_div_assoc]
  exact phaseWindowSum_odd_rat_eq_zero_iff p hodd hq hcop N

/-- Both phase moments and the shifted combination are nonzero on the whole
exceptional progression, and the complex leading coefficient is attained. -/
theorem odd_rational_linear (p : ℤ) {q : ℕ} (hodd : Odd q) (hq : 3 ≤ q)
    (hcop : Int.gcd p q = 1) (N : ℕ) (m s : ℝ) (hm : m ≠ 0)
    (hN : ∃ k : ℕ, N = q * k + (q - 1) / 2) :
    let θ := 2 * Real.pi * (p : ℝ) / q
    moment1 θ N ≠ 0 ∧ moment2 θ N ≠ 0 ∧ shifted N s θ ≠ 0 ∧
      coefficient N m s θ ≠ 0 ∧
      Tendsto (fun β : ℝ => susceptibility N m s ((p : ℝ) / q) β / (β : ℂ))
        atTop (𝓝 (coefficient N m s θ)) := by
  have h := (phaseWindowSum_odd_rat_eq_zero_iff p hodd hq hcop N).mpr hN
  refine ⟨moment1_ne_zero_of_phaseWindowSum_eq_zero h,
    moment2_ne_zero_of_phaseWindowSum_eq_zero h, shifted_ne_zero s h,
    coefficient_ne_zero s hm h, ?_⟩
  rw [mul_div_assoc] at h ⊢
  exact linear_limit N m s _ hm h

end

/-- Extension of the finite-β setting of Ai:2025quf, `clearingcomment.tex:L161–164`.
The classification across twists is a new result for the T001-16 model. -/
def fixed_cutoff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorPoisson.FixedCutoff.tendsto_zero_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .max⟩

end LeanHEP.Topics.StrongCP.RotorPoisson.FixedCutoff
