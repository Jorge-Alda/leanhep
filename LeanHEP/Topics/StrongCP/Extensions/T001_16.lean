/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Claims.RotorAndChiralEFT
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Poisson summation and winding-sector susceptibility

Extension of the fixed-sector calculation in `Ai:2025quf` (arXiv:2511.04216v1,
`clearingcomment.tex:L161-L164`), following `ANOM-001-02`.
-/

namespace LeanHEP.Topics.StrongCP.RotorPoisson

open Complex Filter
open scoped Topology BigOperators

/-- Gaussian winding weight. The parameters are
`a = 2πm/β`, `s = Δφ₀/(2π)`, and `t = θ/(2π)`. -/
noncomputable def weight (a s t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-↑Real.pi * ↑a * ((k : ℂ) + ↑s) ^ 2 +
    2 * ↑Real.pi * I * ↑t * (k : ℂ))

/-- Fourier image weight for the shifted and twisted Gaussian. -/
noncomputable def imageWeight (a s t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-↑Real.pi / ↑a * ((n : ℂ) - ↑t) ^ 2 +
    2 * ↑Real.pi * I * ↑s * ((n : ℂ) - ↑t))

/-- Exact Poisson identity for the rotor partition sum at positive Gaussian scale. -/
theorem poisson (a s t : ℝ) (ha : 0 < a) :
    (∑' k : ℤ, weight a s t k) =
      1 / (a : ℂ) ^ (1 / 2 : ℂ) * ∑' n : ℤ, imageWeight a s t n := by
  let b : ℂ := -(a : ℂ) * ↑s + I * ↑t
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have h := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa) b
  let c : ℂ := -↑Real.pi * ↑a * (s : ℂ) ^ 2
  have hw (k : ℤ) : weight a s t k =
      Complex.exp c * Complex.exp (-↑Real.pi * ↑a * (k : ℂ) ^ 2 +
        2 * ↑Real.pi * b * (k : ℂ)) := by
    rw [weight, ← Complex.exp_add]
    congr 1
    dsimp [b, c]
    ring
  have hi (n : ℤ) : imageWeight a s t n =
      Complex.exp c * Complex.exp (-↑Real.pi / ↑a * ((n : ℂ) + I * b) ^ 2) := by
    rw [imageWeight, ← Complex.exp_add]
    congr 1
    have hb : (n : ℂ) + I * b = (n : ℂ) - ↑t - I * ↑a * ↑s := by
      dsimp [b]
      calc
        _ = (n : ℂ) - I * ↑a * ↑s + (I ^ 2) * ↑t := by ring
        _ = _ := by rw [I_sq]; ring
    rw [hb]
    dsimp [c]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hw, hi, tsum_mul_left]
  rw [h]
  ring

/-- The order-`j` moment numerator restricted to a finite set of winding sectors. -/
noncomputable def cutoffMoment (K : Finset ℤ) (j : ℕ) (a s t : ℝ) : ℂ :=
  ∑ k ∈ K, (k : ℂ) ^ j * weight a s t k

/-- The unnormalized Fourier phase sum is the limiting cutoff denominator. -/
theorem cutoffMoment_tendsto (K : Finset ℤ) (j : ℕ) (m s t : ℝ) :
    Tendsto (fun β : ℝ => cutoffMoment K j (2 * Real.pi * m / β) s t)
      atTop (𝓝 (cutoffMoment K j 0 s t)) := by
  have hcont : Continuous fun a : ℝ => cutoffMoment K j a s t := by
    unfold cutoffMoment
    apply continuous_finsetSum
    intro k _
    have hlinear : Continuous (fun a : ℝ =>
        -(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2) :=
      (continuous_ofReal.const_mul (-(Real.pi : ℂ))).mul_const _
    have hexponent : Continuous (fun a : ℝ =>
        -(Real.pi : ℂ) * (a : ℂ) * ((k : ℂ) + (s : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * I * (t : ℂ) * (k : ℂ)) :=
      hlinear.add continuous_const
    exact hexponent.cexp.const_mul ((k : ℂ) ^ j)
  exact hcont.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop tendsto_id)

/-- At fixed cutoff, the connected moment divided by β vanishes if its limiting
denominator is nonzero. This holds for every nonempty cutoff at zero twist. -/
theorem cutoff_connected_tendsto_zero (K : Finset ℤ) (m s t : ℝ)
    (hK : cutoffMoment K 0 0 s t ≠ 0) :
    Tendsto (fun β : ℝ =>
      (cutoffMoment K 2 (2 * Real.pi * m / β) s t /
        cutoffMoment K 0 (2 * Real.pi * m / β) s t -
        (cutoffMoment K 1 (2 * Real.pi * m / β) s t /
          cutoffMoment K 0 (2 * Real.pi * m / β) s t) ^ 2) * (↑β : ℂ)⁻¹)
      atTop (𝓝 0) := by
  have h (j : ℕ) := cutoffMoment_tendsto K j m s t
  have hinv : Tendsto (fun β : ℝ => (↑β : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  simpa only [Pi.div_apply, mul_zero] using (((h 2).div (h 0) hK).sub
    (((h 1).div (h 0) hK).pow 2)).mul hinv

/-- At zero twist the limiting cutoff denominator counts the retained sectors. -/
theorem cutoff_zero_twist_denominator (K : Finset ℤ) (s : ℝ) :
    cutoffMoment K 0 0 s 0 = (K.card : ℂ) := by
  simp [cutoffMoment, weight]

/-- Unrestricted order-`j` winding moment numerator at finite inverse temperature. -/
noncomputable def moment (j : ℕ) (m β s t : ℝ) : ℂ :=
  ∑' k : ℤ, (k : ℂ) ^ j * weight (2 * Real.pi * m / β) s t k

/-- Connected winding susceptibility. The partition denominator is `moment 0 m β s t`. -/
noncomputable def connected (m β s t : ℝ) : ℂ :=
  (moment 2 m β s t / moment 0 m β s t -
    (moment 1 m β s t / moment 0 m β s t) ^ 2) / ↑β

/-- Fourier image moments after extracting the common weight at image `r` and
centering all powers at `r`. -/
noncomputable def imageMoment (j : ℕ) (m β s t : ℝ) (r : ℤ) : ℂ :=
  ∑' n : ℤ, ((n : ℂ) - (r : ℂ)) ^ j * Complex.exp
    (-↑β / (2 * ↑m) * (((n : ℂ) - ↑t) ^ 2 - ((r : ℂ) - ↑t) ^ 2) +
      2 * ↑Real.pi * I * ↑s * ((n : ℂ) - (r : ℂ)))

/-- The gap to another image grows at least quadratically with its distance
from the unique nearest image. -/
theorem image_gap (t : ℝ) (r n : ℤ) (hn : n ≠ r) :
    (1 - 2 * |t - (r : ℝ)|) * ((n : ℝ) - (r : ℝ)) ^ 2 ≤
      ((n : ℝ) - t) ^ 2 - ((r : ℝ) - t) ^ 2 := by
  let k : ℝ := (n : ℝ) - (r : ℝ)
  have hk : 1 ≤ |k| := by
    have hz : (1 : ℤ) ≤ |n - r| := by
      have h := abs_pos.mpr (sub_ne_zero.mpr hn)
      omega
    dsimp [k]
    exact_mod_cast hz
  have he : |2 * (t - (r : ℝ)) * k| = 2 * |t - (r : ℝ)| * |k| := by
    simp [abs_mul]
  have hl := le_abs_self (2 * (t - (r : ℝ)) * k)
  rw [he] at hl
  have hs : k ^ 2 = |k| ^ 2 := (sq_abs k).symm
  have hp := mul_nonneg (sub_nonneg.mpr hk) (abs_nonneg k)
  have hq : |k| ≤ |k| ^ 2 := by nlinarith only [hp]
  have hq' := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * |t - (r : ℝ)| by positivity)
  have hd : ((n : ℝ) - t) ^ 2 - ((r : ℝ) - t) ^ 2 =
      k ^ 2 - 2 * (t - (r : ℝ)) * k := by dsimp [k]; ring
  change _ * k ^ 2 ≤ _
  rw [hd, hs]
  linarith only [hl, hq']

theorem summable_centered_gaussian (d : ℝ) (hd : 0 < d) (r : ℤ) (j : ℕ) :
    Summable fun n : ℤ => |(n : ℝ) - (r : ℝ)| ^ j *
      Real.exp (-d * ((n : ℝ) - (r : ℝ)) ^ 2) := by
  let e : ℤ ≃ ℤ := Equiv.addRight (-r)
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0
    (div_pos hd Real.pi_pos) j
  have h' : Summable (fun n : ℤ => |(n : ℝ)| ^ j * Real.exp (-d * (n : ℝ) ^ 2)) := by
    convert h using 2 with n
    rw [mul_zero, zero_mul, sub_zero, Int.cast_abs, show -Real.pi * (d / Real.pi * (n : ℝ) ^ 2) =
      -d * (n : ℝ) ^ 2 by field_simp]
  simpa [e, sub_eq_add_neg, Function.comp_def] using (e.summable_iff.mpr h')

/-- Extracting the nearest Fourier image leaves an exponentially suppressed
tail, even after multiplying the tail by a fixed power of inverse temperature. -/
theorem image_moment_scaled_limit (m s t : ℝ) (r : ℤ) (hm : 0 < m)
    (hr : |t - (r : ℝ)| < 1 / 2) (j p : ℕ) (hp : p = 0 ∨ 0 < j) :
    Tendsto (fun β : ℝ => (β : ℂ) ^ p * imageMoment j m β s t r)
      atTop (𝓝 ((0 : ℂ) ^ j)) := by
  let d : ℝ := (1 - 2 * |t - (r : ℝ)|) / (4 * m)
  have hd : 0 < d := div_pos (by linarith) (by positivity)
  let k (n : ℤ) : ℝ := (n : ℝ) - (r : ℝ)
  let rate (n : ℤ) : ℝ := (((n : ℝ) - t) ^ 2 - ((r : ℝ) - t) ^ 2) / (2 * m)
  let phase (n : ℤ) : ℂ := Complex.exp (I * (↑(2 * Real.pi * s * k n) : ℂ))
  let f (β : ℝ) (n : ℤ) : ℂ :=
    ((β ^ p * Real.exp (-β * rate n) : ℝ) : ℂ) * (↑(k n) : ℂ) ^ j * phase n
  let g (n : ℤ) : ℂ := if n = r then (0 : ℂ) ^ j else 0
  have hrate (n : ℤ) (hn : n ≠ r) : 2 * d * k n ^ 2 ≤ rate n := by
    dsimp [d, k, rate]
    have h := image_gap t r n hn
    calc
      _ = ((1 - 2 * |t - (r : ℝ)|) * ((n : ℝ) - (r : ℝ)) ^ 2) / (2 * m) := by
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
  have hk (n : ℤ) (hn : n ≠ r) : 1 ≤ k n ^ 2 := by
    have hz : (1 : ℤ) ≤ (n-r)^2 := by
      have : 0 < (n-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
      omega
    dsimp [k]
    exact_mod_cast hz
  have hrd (n : ℤ) (hn : n ≠ r) : 0 < rate n :=
    lt_of_lt_of_le (by have := hk n hn; positivity) (hrate n hn)
  have hnorm (β : ℝ) (hβ : 0 ≤ β) (n : ℤ) :
      ‖f β n‖ = β ^ p * Real.exp (-β * rate n) * |k n| ^ j := by
    have hphase : ‖phase n‖ = 1 := by simp [phase, Complex.norm_exp, Complex.mul_re]
    simp only [f, norm_mul, norm_pow, hphase, mul_one, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_of_nonneg hβ, abs_of_pos (Real.exp_pos _)]
  have hdom (j : ℕ) := summable_centered_gaussian d hd r j
  let C : ℝ := (p.factorial : ℝ) / d ^ p
  have hfr (β : ℝ) : f β r = (0 : ℂ) ^ j := by
    rcases hp with h | h
    · simp [f, phase, rate, k, h]
    · simp [f, phase, rate, k, zero_pow h.ne']
  have hb : ∀ᶠ β : ℝ in atTop, ∀ n : ℤ,
      ‖f β n‖ ≤ C * (|k n| ^ j * Real.exp (-d * k n ^ 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ n
    by_cases hn : n = r
    · subst n
      rw [hfr]
      rcases hp with h | h
      · simp [C, h, k, norm_pow, norm_zero, abs_zero]
      · simp [k, h.ne']
    have hpoly : β ^ p ≤ C * Real.exp (β * d) := by
      have h := Real.pow_div_factorial_le_exp (β * d) (show 0 ≤ β * d by positivity) p
      rw [mul_pow, div_le_iff₀ (by positivity : 0 < (p.factorial : ℝ))] at h
      dsimp only [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hd _)]
      simpa [mul_comm] using h
    have hgap := hrate n hn
    have hsq := hk n hn
    have hexp : β * d - β * rate n ≤ -d * k n ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hgap (show 0 ≤ β by positivity)
      have h₂ : d ≤ d * k n ^ 2 := by nlinarith only [mul_le_mul_of_nonneg_left hsq hd.le]
      have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ β by positivity)
      have h₄ := mul_le_mul_of_nonneg_right hβ (show 0 ≤ d * k n ^ 2 by positivity)
      linarith only [h₁, h₃, h₄]
    rw [hnorm β (by positivity)]
    calc
      _ ≤ (C * Real.exp (β * d)) * Real.exp (-β * rate n) * |k n| ^ j := by gcongr
      _ = C * Real.exp (β * d - β * rate n) * |k n| ^ j := by rw [mul_assoc C, ← Real.exp_add, sub_eq_add_neg, neg_mul]
      _ ≤ _ := by
        rw [mul_comm (|k n| ^ j), ← mul_assoc]
        gcongr
  have htend (n : ℤ) : Tendsto (f · n) atTop (𝓝 (g n)) := by
    by_cases hn : n = r
    · subst n
      simpa only [hfr, g, ite_eq_left rfl] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ) ^ j) atTop _)
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp
      (tendsto_id.atTop_mul_const (hrd n hn))
    have hreal : Tendsto (fun β : ℝ => β ^ p * Real.exp (-β * rate n)) atTop (𝓝 0) := by
      have hdiv := (h.div_const (rate n ^ p))
      rw [zero_div] at hdiv
      refine hdiv.congr (fun β => ?_)
      simp only [Function.comp_def, id_eq, mul_pow, neg_mul]
      field_simp [(hrd n hn).ne']
    have hc : Tendsto (fun β : ℝ => ((β ^ p * Real.exp (-β * rate n) : ℝ) : ℂ))
        atTop (𝓝 0) :=
      (continuous_ofReal.continuousAt.tendsto.comp hreal : Tendsto _ _ (𝓝 ((0 : ℝ) : ℂ)))
    simpa [f, g, hn] using (hc.mul_const ((↑(k n) : ℂ) ^ j)).mul_const (phase n)
  have h := tendsto_tsum_of_dominated_convergence ((hdom j).mul_left C) htend hb
  have hg : (∑' n, g n) = (0 : ℂ) ^ j := by
    simp [g]
  rw [hg] at h
  refine h.congr fun β => ?_
  rw [imageMoment, ← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold f phase rate k
  push_cast
  rw [Complex.exp_add]
  have hphase : I * (2 * (Real.pi : ℂ) * ↑s * ((n : ℂ) - ↑r)) =
      2 * ↑Real.pi * I * ↑s * ((n : ℂ) - ↑r) := by ring
  rw [hphase, show -(β : ℂ) * ((((n : ℂ) - ↑t) ^ 2 - ((r : ℂ) - ↑t) ^ 2) /
      (2 * ↑m)) = -(β : ℂ) / (2 * ↑m) * (((n : ℂ) - ↑t) ^ 2 - ((r : ℂ) - ↑t) ^ 2) by
        ring]
  ring

theorem image_moment_limits (m s t : ℝ) (r : ℤ) (hm : 0 < m)
    (hr : |t - (r : ℝ)| < 1 / 2) :
    Tendsto (fun β : ℝ => imageMoment 0 m β s t r) atTop (𝓝 1) ∧
    Tendsto (fun β : ℝ => imageMoment 1 m β s t r) atTop (𝓝 0) ∧
    (∀ j : ℕ, 0 < j → Tendsto (fun β : ℝ => ↑β * imageMoment j m β s t r)
      atTop (𝓝 0)) := by
  constructor
  · simpa using image_moment_scaled_limit m s t r hm hr 0 0 (Or.inl rfl)
  constructor
  · simpa using image_moment_scaled_limit m s t r hm hr 1 0 (Or.inl rfl)
  · intro j hj
    simpa [zero_pow hj.ne'] using image_moment_scaled_limit m s t r hm hr j 1 (Or.inr hj)

/-- The order-`j` moment of the Jacobi theta series in its lattice index. -/
noncomputable def thetaMoment (j : ℕ) (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, (n : ℂ) ^ j * jacobiTheta₂_term n z τ

/-- Each theta moment can be differentiated in its first argument. The same
summable bound applies throughout an open strip around the evaluation point. -/
theorem hasDerivAt_thetaMoment (j : ℕ) (z τ : ℂ) (hτ : 0 < τ.im) :
    HasDerivAt (fun w : ℂ => thetaMoment j w τ)
      (2 * ↑Real.pi * I * thetaMoment (j + 1) z τ) z := by
  let S := |z.im| + 1
  let V : Set ℂ := {w | |w.im| < S}
  have hVo : IsOpen V := isOpen_Iio.preimage (_root_.continuous_abs.comp continuous_im)
  have hVc : Convex ℝ V := by
    simpa only [V, Set.ofPred_and, abs_lt] using
      (convex_halfSpace_im_gt (-S)).inter (convex_halfSpace_im_lt S)
  have hz : z ∈ V := by change |z.im| < |z.im| + 1; linarith
  let D : ℂ := 2 * ↑Real.pi * I
  let f (n : ℤ) (w : ℂ) := (n : ℂ) ^ j * jacobiTheta₂_term n w τ
  let f' (n : ℤ) (w : ℂ) := D * ((n : ℂ) ^ (j + 1) * jacobiTheta₂_term n w τ)
  have hf (n : ℤ) (w : ℂ) : HasDerivAt (f n) (f' n w) w := by
    have hlin : HasDerivAt (fun u : ℂ => D * (n : ℂ) * u + ↑Real.pi * I * (n : ℂ) ^ 2 * τ)
        (D * (n : ℂ)) w := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id w).const_mul (D * (n : ℂ))).add_const
        (↑Real.pi * I * (n : ℂ) ^ 2 * τ))
    refine (hlin.cexp.const_mul ((n : ℂ) ^ j)).congr_deriv ?_
    unfold f' jacobiTheta₂_term
    rw [pow_succ]
    ring
  let B (p : ℕ) (n : ℤ) := (|(n : ℝ)| ^ p) *
    Real.exp (-Real.pi * (τ.im * (n : ℝ) ^ 2 - 2 * S * |(n : ℝ)|))
  have hB (p : ℕ) : Summable (B p) := by
    simpa only [B, Int.cast_abs] using summable_pow_mul_jacobiTheta₂_term_bound S hτ p
  have hbound (p : ℕ) (n : ℤ) (w : ℂ) (hw : w ∈ V) :
      ‖(n : ℂ) ^ p * jacobiTheta₂_term n w τ‖ ≤ B p n := by
    dsimp only [B]
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    have h := norm_jacobiTheta₂_term_le hτ (le_of_lt (show |w.im| < S from hw)) le_rfl n
    exact mul_le_mul_of_nonneg_left (by simpa only [Int.cast_abs] using h) (by positivity)
  have hsum : Summable (fun n => f n z) := (hB j).of_norm_bounded
    (fun n => hbound j n z hz)
  have hderiv := hasDerivAt_tsum_of_isPreconnected ((hB (j + 1)).mul_left ‖D‖)
    hVo hVc.isPreconnected (fun n w _ => hf n w)
    (fun n w hw => by
      dsimp only [f']
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound (j + 1) n w hw) (norm_nonneg _))
    hz hsum hz
  simpa only [thetaMoment, f, f', tsum_mul_left, D] using hderiv

set_option maxHeartbeats 800000 in
/-- The theta transformation in the variable that generates the moments.
The right-hand index is shifted so that zero represents the chosen image. -/
theorem theta_transform_centered (a : ℝ) (ha : 0 < a) (z : ℂ) (r : ℤ) :
    thetaMoment 0 z (I * ↑a) =
      (1 / (a : ℂ) ^ (1 / 2 : ℂ) *
        Complex.exp (-↑Real.pi / ↑a * ((r : ℂ) - z) ^ 2)) *
        thetaMoment 0 (-I / ↑a * (z - (r : ℂ))) (I / ↑a) := by
  let b := I * z
  let C : ℂ := 1 / (a : ℂ) ^ (1 / 2 : ℂ)
  let F (n : ℤ) := Complex.exp (-(Real.pi : ℂ) * ↑a * (n : ℂ) ^ 2 +
    2 * ↑Real.pi * b * (n : ℂ))
  let G (n : ℤ) := Complex.exp (-(Real.pi : ℂ) / ↑a * ((n : ℂ) + I * b) ^ 2)
  let E := Complex.exp (-(Real.pi : ℂ) / ↑a * ((r : ℂ) - z) ^ 2)
  let H (n : ℤ) := jacobiTheta₂_term n (-I / ↑a * (z - (r : ℂ))) (I / ↑a)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hib : I * b = -z := by
    dsimp [b]
    rw [← mul_assoc, ← pow_two, I_sq, neg_one_mul]
  have hleft : thetaMoment 0 z (I * ↑a) = ∑' n, F n := by
    simp only [thetaMoment, pow_zero, one_mul]
    apply tsum_congr
    intro n
    unfold F jacobiTheta₂_term b
    congr 1
    linear_combination ↑Real.pi * (n : ℂ) ^ 2 * ↑a * I_sq
  let e : ℤ ≃ ℤ := Equiv.addRight r
  have hright (n : ℤ) : G (e n) = E * H n := by
    have hend : e n = n + r := rfl
    unfold G E H jacobiTheta₂_term
    rw [hend, hib, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  calc
    _ = ∑' n, F n := hleft
    _ = C * ∑' n, G n := Complex.tsum_exp_neg_quadratic (by simpa) b
    _ = C * ∑' n, G (e n) := congrArg (fun x : ℂ => C * x) (e.tsum_eq G).symm
    _ = C * ∑' n, E * H n := congrArg (fun x : ℂ => C * x) (tsum_congr hright)
    _ = _ := by
      rw [tsum_mul_left, ← mul_assoc]
      simp only [thetaMoment, pow_zero, one_mul, H, E, C]


set_option maxHeartbeats 800000 in
/-- The transformation of the normalized connected theta moment under a
Gaussian prefactor and a linear change of its complex argument. -/
theorem theta_connected_transform (a : ℝ) (ha : 0 < a) (z : ℂ) (r : ℤ)
    (hZ : thetaMoment 0 (-I / ↑a * (z - (r : ℂ))) (I / ↑a) ≠ 0) :
    thetaMoment 0 z (I * ↑a) ≠ 0 ∧
    (2 * ↑Real.pi * I) ^ 2 *
      (thetaMoment 2 z (I * ↑a) / thetaMoment 0 z (I * ↑a) -
        (thetaMoment 1 z (I * ↑a) / thetaMoment 0 z (I * ↑a)) ^ 2) =
      -(2 * ↑Real.pi) / ↑a + ((-I / ↑a) * (2 * ↑Real.pi * I)) ^ 2 *
        (thetaMoment 2 (-I / ↑a * (z - (r : ℂ))) (I / ↑a) /
          thetaMoment 0 (-I / ↑a * (z - (r : ℂ))) (I / ↑a) -
          (thetaMoment 1 (-I / ↑a * (z - (r : ℂ))) (I / ↑a) /
            thetaMoment 0 (-I / ↑a * (z - (r : ℂ))) (I / ↑a)) ^ 2) := by
  let D : ℂ := 2 * ↑Real.pi * I
  let v : ℂ := -I / ↑a
  let q : ℂ := -↑Real.pi / ↑a
  let c : ℂ := 1 / (a : ℂ) ^ (1 / 2 : ℂ)
  let L (w : ℂ) := 2 * q * (w - (r : ℂ))
  let P (w : ℂ) := c * Complex.exp (q * (w - (r : ℂ)) ^ 2)
  let T (j : ℕ) (w : ℂ) := thetaMoment j w (I * ↑a)
  let U (j : ℕ) (w : ℂ) := thetaMoment j (v * (w - (r : ℂ))) (I / ↑a)
  have hτ : 0 < (I * (a : ℂ)).im := by simpa [Complex.mul_im] using ha
  have hσ : 0 < (I / (a : ℂ)).im := by
    simpa using one_div_pos.mpr ha
  have hT (j : ℕ) (w : ℂ) : HasDerivAt (T j) (D * T (j + 1) w) w :=
    hasDerivAt_thetaMoment j w _ hτ
  have hU (j : ℕ) (w : ℂ) : HasDerivAt (U j) (v * D * U (j + 1) w) w := by
    have hw : HasDerivAt (fun y : ℂ => v * (y - (r : ℂ))) v w := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id w).sub_const (r : ℂ)).const_mul v)
    have h := (hasDerivAt_thetaMoment j (v * (w - (r : ℂ))) _ hσ).comp w hw
    exact h.congr_deriv (by dsimp only [D, U]; ring)
  have hL (w : ℂ) : HasDerivAt L (2 * q) w := by
    simpa only [L, id_eq, mul_one] using
      (((hasDerivAt_id w).sub_const (r : ℂ)).const_mul (2 * q))
  have hP (w : ℂ) : HasDerivAt P (P w * L w) w := by
    have h : HasDerivAt (fun y : ℂ => q * (y - (r : ℂ)) ^ 2) (L w) w := by
      refine ((((hasDerivAt_id w).sub_const (r : ℂ)).pow 2).const_mul q).congr_deriv ?_
      simp only [L, id_eq, Nat.reduceSub, pow_one, mul_one]
      ring
    exact (h.cexp.const_mul c).congr_deriv (by dsimp only [P]; ring)
  have h0 (w : ℂ) : T 0 w = P w * U 0 w := by
    have hsq : ((r : ℂ) - w) ^ 2 = (w - (r : ℂ)) ^ 2 := by ring
    simpa only [T, U, P, c, q, v, hsq] using
      theta_transform_centered a ha w r
  let V (w : ℂ) := L w * U 0 w + v * D * U 1 w
  have h1 (w : ℂ) : D * T 1 w = P w * V w := by
    have hleft := hT 0 w
    have hright := (hP w).mul (hU 0 w)
    have he := hleft.unique (hright.congr_of_eventuallyEq
      (Eventually.of_forall h0))
    dsimp only [V]
    linear_combination he
  have hV (w : ℂ) : HasDerivAt V
      (2 * q * U 0 w + L w * (v * D * U 1 w) + (v * D) ^ 2 * U 2 w) w := by
    have h := ((hL w).mul (hU 0 w)).add ((hU 1 w).const_mul (v * D))
    exact h.congr_deriv (by ring)
  have h2 (w : ℂ) : D ^ 2 * T 2 w =
      P w * ((L w ^ 2 + 2 * q) * U 0 w +
        2 * L w * (v * D) * U 1 w + (v * D) ^ 2 * U 2 w) := by
    have he := ((hT 1 w).const_mul D).unique (((hP w).mul (hV w)).congr_of_eventuallyEq
      (Eventually.of_forall h1))
    dsimp only [V] at he
    linear_combination he
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hPc : P z ≠ 0 := mul_ne_zero (one_div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl haC))) (exp_ne_zero _)
  have hU0 : U 0 z ≠ 0 := hZ
  have hT0 : T 0 z ≠ 0 := (h0 z).symm ▸ mul_ne_zero hPc hU0
  have h1norm : D * (T 1 z / T 0 z) = L z + v * D * (U 1 z / U 0 z) := by
    rw [← mul_div_assoc, h1, h0]
    dsimp only [V]
    field_simp
  have h2norm : D ^ 2 * (T 2 z / T 0 z) =
      L z ^ 2 + 2 * q + 2 * L z * (v * D) * (U 1 z / U 0 z) +
        (v * D) ^ 2 * (U 2 z / U 0 z) := by
    rw [← mul_div_assoc, h2, h0]
    field_simp
  refine ⟨hT0, ?_⟩
  have he : D ^ 2 * (T 2 z / T 0 z - (T 1 z / T 0 z) ^ 2) =
      2 * q + (v * D) ^ 2 * (U 2 z / U 0 z - (U 1 z / U 0 z) ^ 2) := by
    rw [mul_sub, ← mul_pow, h1norm, h2norm]
    ring
  have hq : 2 * q = -(2 * (Real.pi : ℂ)) / ↑a := by
    dsimp only [q]
    ring
  rw [hq] at he
  exact he

/-- Moment transfer from the partition identity. Differentiate the two absolutely
convergent series twice in the twist; local Gaussian majorants justify both
derivative interchanges. Centering the Fourier image moments cancels all terms
linear in the choice of image in the connected combination. -/
theorem connected_eq_image_variance (m β s t : ℝ) (r : ℤ)
    (hm : 0 < m) (hβ : 0 < β) (hZ : imageMoment 0 m β s t r ≠ 0) :
    moment 0 m β s t ≠ 0 ∧
    connected m β s t =
      ↑(rotorContactSusceptibility m) -
        (↑β * imageMoment 2 m β s t r / imageMoment 0 m β s t r -
          (↑β * imageMoment 1 m β s t r / imageMoment 0 m β s t r) *
          (imageMoment 1 m β s t r / imageMoment 0 m β s t r)) /
          (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2) := by
  let a := 2 * Real.pi * m / β
  let z : ℂ := ↑t + I * ↑a * ↑s
  let K : ℂ := Complex.exp (-↑Real.pi * ↑a * (s : ℂ) ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hmC : (m : ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have hβC : (β : ℂ) ≠ 0 := ofReal_ne_zero.mpr hβ.ne'
  have hπC : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hK : K ≠ 0 := exp_ne_zero _
  have hpi : (Real.pi : ℂ) / ↑a = ↑β / (2 * ↑m) := by
    dsimp only [a]
    push_cast
    field_simp
  have hwind (j : ℕ) : moment j m β s t = K * thetaMoment j z (I * ↑a) := by
    rw [thetaMoment, ← tsum_mul_left]
    apply tsum_congr
    intro n
    change (n : ℂ) ^ j * weight a s t n = _
    dsimp only [K, weight, jacobiTheta₂_term, z]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring_nf
    rw [I_sq]
    ring
  have himage (j : ℕ) :
      imageMoment j m β s t r = thetaMoment j (-I / ↑a * (z - (r : ℂ))) (I / ↑a) := by
    rw [thetaMoment, imageMoment]
    let e : ℤ ≃ ℤ := Equiv.addRight r
    rw [← e.tsum_eq]
    apply tsum_congr
    intro n
    have hend : e n = n + r := rfl
    rw [hend]
    dsimp only [jacobiTheta₂_term]
    push_cast
    rw [add_sub_cancel_right]
    congr 2
    have hz : -I / ↑a * (z - (r : ℂ)) = ↑s - I / ↑a * ((t : ℂ) - ↑r) := by
      dsimp only [z]
      field_simp
      ring_nf
      rw [I_sq]
      ring
    rw [hz, neg_div, ← hpi]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have h := theta_connected_transform a ha z r (himage 0 ▸ hZ)
  have hnz : moment 0 m β s t ≠ 0 := by rw [hwind]; exact mul_ne_zero hK h.1
  have hratio (j : ℕ) :
      moment j m β s t / moment 0 m β s t =
        thetaMoment j z (I * ↑a) / thetaMoment 0 z (I * ↑a) := by
    rw [hwind j, hwind 0, mul_div_mul_left _ _ hK]
  have hD : (2 * (Real.pi : ℂ) * I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) := by
    rw [mul_pow, I_sq]
    ring
  have hv : (-I / ↑a) * (2 * (Real.pi : ℂ) * I) = ↑β / ↑m := by
    calc
      _ = 2 * ((Real.pi : ℂ) / (a : ℂ)) := by
        field_simp
        ring_nf
        rw [I_sq]
        ring
      _ = _ := by rw [hpi]; ring
  have hq : -(2 * (Real.pi : ℂ)) / ↑a = -(↑β / ↑m) := by
    calc
      _ = -(2 * ((Real.pi : ℂ) / (a : ℂ))) := by ring
      _ = _ := by rw [hpi]; ring
  have he := h.2
  rw [← hratio 1, ← hratio 2, ← himage 0, ← himage 1, ← himage 2, hD, hv, hq] at he
  refine ⟨hnz, ?_⟩
  unfold connected rotorContactSusceptibility
  push_cast
  let X := moment 2 m β s t / moment 0 m β s t -
    (moment 1 m β s t / moment 0 m β s t) ^ 2
  let Y := imageMoment 2 m β s t r / imageMoment 0 m β s t r
  let Z := imageMoment 1 m β s t r / imageMoment 0 m β s t r
  have hh : -(4 * (Real.pi : ℂ) ^ 2) * X = -(↑β / ↑m) +
      (↑β / ↑m) ^ 2 * (Y - Z ^ 2) := he
  have hleft : X / (β : ℂ) = 1 / (4 * (Real.pi : ℂ) ^ 2 * ↑m) -
      (↑β * Y - ↑β * Z * Z) / (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2) := by
    field_simp [hβC, hmC, hπC] at hh ⊢
    linear_combination -hh
  simpa only [X, Y, Z, mul_div_assoc] using hleft

/-- In a unique nearest-image interval, the partition sum is eventually nonzero
and the sum-first susceptibility tends to the contact susceptibility. -/
theorem connected_tendsto_contact (m s t : ℝ) (r : ℤ) (hm : 0 < m)
    (hr : |t - (r : ℝ)| < 1 / 2) :
    (∀ᶠ β : ℝ in atTop, moment 0 m β s t ≠ 0) ∧
    Tendsto (fun β : ℝ => connected m β s t) atTop (𝓝 ↑(rotorContactSusceptibility m)) := by
  obtain ⟨h0, h1, hscaled⟩ := image_moment_limits m s t r hm hr
  have hNZ : ∀ᶠ β : ℝ in atTop, imageMoment 0 m β s t r ≠ 0 :=
    h0.eventually_ne one_ne_zero
  have heq := (eventually_gt_atTop (0 : ℝ)).and hNZ |>.mono
    (fun β h => connected_eq_image_variance m β s t r hm h.1 h.2)
  refine ⟨heq.mono fun _ h => h.1, ?_⟩
  have hfirst := (hscaled 2 (by decide)).div h0 one_ne_zero
  have hsecond := ((hscaled 1 (by decide)).div h0 one_ne_zero).mul
    (h1.div h0 one_ne_zero)
  refine (?_ : Tendsto (fun β : ℝ => _) atTop (𝓝 _)).congr' (heq.mono fun _ h => h.2.symm)
  simpa only [Pi.div_apply, zero_div, zero_mul, sub_zero] using
    (hfirst.sub hsecond |>.div_const (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2)).const_sub
      (↑(rotorContactSusceptibility m) : ℂ)

/-- The excluded twists are exactly the half-integers in the normalized twist `t`. -/
theorem connected_tendsto_contact_off_half_integer (m s t : ℝ) (hm : 0 < m)
    (ht : ∀ r : ℤ, t ≠ (r : ℝ) + 1 / 2) :
    (∀ᶠ β : ℝ in atTop, moment 0 m β s t ≠ 0) ∧
    Tendsto (fun β : ℝ => connected m β s t) atTop (𝓝 ↑(rotorContactSusceptibility m)) := by
  let r := ⌊t + 1 / 2⌋
  have hlo : (r : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have hhi : t + 1 / 2 < (r : ℝ) + 1 := Int.lt_floor_add_one _
  have hne := ht (r - 1)
  push_cast at hne
  apply connected_tendsto_contact m s t r hm
  rw [abs_lt]
  constructor
  · have hlt : (r : ℝ) < t + 1 / 2 := lt_of_le_of_ne hlo (by
      intro heq
      apply hne
      linarith)
    linarith
  · linarith

/-- At a half-integer twist, the two nearest images are `r` and `r + 1`.
The two terms survive with relative phase `exp (2 π i s)`. -/
theorem image_moment_tendsto_half_integer (m s : ℝ) (r : ℤ)
    (hm : 0 < m) (j : ℕ) :
    Tendsto (fun β : ℝ => imageMoment j m β s ((r : ℝ) + 1 / 2) r) atTop
      (𝓝 ((0 : ℂ) ^ j + Complex.exp (2 * ↑Real.pi * I * ↑s))) := by
  let k (n : ℤ) := (n : ℝ) - (r : ℝ)
  let d : ℝ := 1 / (4 * m)
  have hd : 0 < d := by dsimp [d]; positivity
  let q (n : ℤ) := k n * (k n - 1) / (2 * m)
  let u := Complex.exp (2 * ↑Real.pi * I * ↑s)
  let f (β : ℝ) (n : ℤ) := (↑(k n) : ℂ) ^ j * (↑(Real.exp (-β * q n)) : ℂ) *
    Complex.exp (I * (↑(2 * Real.pi * s * k n) : ℂ))
  let g (n : ℤ) : ℂ := (if n = r then (0 : ℂ) ^ j else 0) +
    if n = r + 1 then u else 0
  have hqlower (n : ℤ) : d * (k n ^ 2 - 1) ≤ q n := by
    have hh := sq_nonneg (k n - 1)
    dsimp only [d, q]
    field_simp
    linarith
  have hqnonneg (n : ℤ) : 0 ≤ q n := by
    have hh : 0 ≤ (n - r) * (n - r - 1) := by
      by_cases hn : n ≤ r
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    dsimp only [q, k]
    apply div_nonneg _ (by positivity)
    exact_mod_cast hh
  have hb : ∀ᶠ β : ℝ in atTop, ∀ n : ℤ,
      ‖f β n‖ ≤ Real.exp d * (|k n| ^ j * Real.exp (-d * k n ^ 2)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ n
    have hphase : ‖Complex.exp (I * (↑(2 * Real.pi * s * k n) : ℂ))‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    have hrate : -β * q n ≤ d + -d * (k n ^ 2) := by
      have hh := mul_le_mul_of_nonneg_right hβ (hqnonneg n)
      linarith [hqlower n]
    simp only [f, norm_mul, norm_pow, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |k n| ^ j * Real.exp (d + -d * (k n ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrate) (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hp (n : ℤ) : Tendsto (f · n) atTop (𝓝 (g n)) := by
    by_cases hr : n = r
    · subst n
      simp [f, g, q, k]
    by_cases hr' : n = r + 1
    · subst n
      simp [f, g, q, k, u, Int.cast_add, mul_comm, mul_left_comm]
    have hz : q n ≠ 0 := by
      have h₀ : n-r ≠ 0 := sub_ne_zero.mpr hr
      have h₁ : n-r-1 ≠ 0 := by omega
      have h₀' : k n ≠ 0 := by dsimp [k]; exact_mod_cast h₀
      have h₁' : k n - 1 ≠ 0 := by dsimp [k]; exact_mod_cast h₁
      exact div_ne_zero (mul_ne_zero h₀' h₁') (by positivity)
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr (lt_of_le_of_ne (hqnonneg n) hz.symm)))
    have h' : Tendsto (fun β : ℝ => (↑(Real.exp (-β * q n)) : ℂ)) atTop (𝓝 0) := by
      have hcast := continuous_ofReal.continuousAt.tendsto.comp h
      simpa only [Function.comp_def, id_eq, mul_neg, neg_mul, ofReal_zero] using hcast
    simpa [f, g, hr, hr'] using
      (h'.const_mul ((↑(k n) : ℂ) ^ j)).mul_const
        (Complex.exp (I * (↑(2 * Real.pi * s * k n) : ℂ)))
  have hs := (summable_centered_gaussian d hd r j).mul_left (Real.exp d)
  have h := tendsto_tsum_of_dominated_convergence hs hp hb
  have hs₀ : Summable (fun n : ℤ => if n = r then (0 : ℂ) ^ j else 0) := (hasSum_ite_eq _ _).summable
  have hs₁ : Summable (fun n : ℤ => if n = r + 1 then u else 0) := (hasSum_ite_eq _ _).summable
  have hg : (∑' n, g n) = (0 : ℂ) ^ j + u := by
    dsimp only [g]
    rw [hs₀.tsum_add hs₁, tsum_ite_eq, tsum_ite_eq]
  rw [hg] at h
  refine h.congr fun β => ?_
  unfold imageMoment
  apply tsum_congr
  intro n
  dsimp only [f, q, k]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- If the two leading phases do not cancel at a half-integer twist, the
susceptibility divided by inverse temperature has a nonzero limiting coefficient. -/
theorem connected_scaled_tendsto_half_integer (m s : ℝ) (r : ℤ)
    (hm : 0 < m) (hs : 1 + Complex.exp (2 * ↑Real.pi * I * ↑s) ≠ 0) :
    (∀ᶠ β : ℝ in atTop, moment 0 m β s ((r : ℝ) + 1 / 2) ≠ 0) ∧
    Tendsto (fun β : ℝ => connected m β s ((r : ℝ) + 1 / 2) / ↑β) atTop
      (𝓝 (-(Complex.exp (2 * ↑Real.pi * I * ↑s) /
          (1 + Complex.exp (2 * ↑Real.pi * I * ↑s)) ^ 2) /
        (4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2))) := by
  let t := (r : ℝ) + 1 / 2
  let u := Complex.exp (2 * ↑Real.pi * I * ↑s)
  let c : ℂ := 4 * (Real.pi : ℂ) ^ 2 * (m : ℂ) ^ 2
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (pow_ne_zero _ (ofReal_ne_zero.mpr hm.ne'))
  have h0 : Tendsto (fun β : ℝ => imageMoment 0 m β s t r) atTop (𝓝 (1 + u)) := by
    simpa [t, u] using image_moment_tendsto_half_integer m s r hm 0
  have h1 : Tendsto (fun β : ℝ => imageMoment 1 m β s t r) atTop (𝓝 u) := by
    simpa [t, u] using image_moment_tendsto_half_integer m s r hm 1
  have h2 : Tendsto (fun β : ℝ => imageMoment 2 m β s t r) atTop (𝓝 u) := by
    simpa [t, u] using image_moment_tendsto_half_integer m s r hm 2
  have hNZ := h0.eventually_ne hs
  have hinv : Tendsto (fun β : ℝ => (↑β : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hvar : u / (1 + u) - (u / (1 + u)) ^ 2 = u / (1 + u) ^ 2 := by
    field_simp [show 1 + u ≠ 0 from hs]
    ring
  have huv := ((h2.div h0 hs).sub ((h1.div h0 hs).pow 2)).div_const c
  rw [hvar] at huv
  have hlim := (hinv.const_mul (↑(rotorContactSusceptibility m) : ℂ)).sub huv
  have heq := (eventually_gt_atTop (0 : ℝ)).and hNZ |>.mono
    (fun β h => connected_eq_image_variance m β s t r hm h.1 h.2)
  refine ⟨heq.mono fun _ h => h.1, ?_⟩
  have hscaled :
      Tendsto (fun β : ℝ => ↑(rotorContactSusceptibility m) * (↑β : ℂ)⁻¹ -
        (imageMoment 2 m β s t r / imageMoment 0 m β s t r -
          (imageMoment 1 m β s t r / imageMoment 0 m β s t r) ^ 2) / c)
        atTop (𝓝 (-(u / (1 + u) ^ 2) / c)) := by
    simpa only [mul_zero, zero_sub, neg_div, Pi.div_apply] using hlim
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), heq, hNZ] with β hβ hβeq hβNZ
  rw [hβeq.2]
  dsimp only [c]
  field_simp [ofReal_ne_zero.mpr hβ.ne', hc, hβNZ, ofReal_ne_zero.mpr hm.ne',
    ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- If the twist and endpoint shift are both half-integers in the normalized
parameters, reflection of the lattice pairs every weight with its negative. -/
theorem partition_zero_at_half_integer_pair (m β : ℝ) (p q : ℤ) :
    moment 0 m β ((q : ℝ) + 1 / 2) ((p : ℝ) + 1 / 2) = 0 := by
  let a := 2 * Real.pi * m / β
  let s : ℝ := (q : ℝ) + 1 / 2
  let t : ℝ := (p : ℝ) + 1 / 2
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight (-(2 * q + 1)))
  have he (k : ℤ) : e k = -k - (2 * q + 1) := by
    change -k + -(2 * q + 1) = _
    rw [sub_eq_add_neg]
  have hw (k : ℤ) : weight a s t (e k) = -weight a s t k := by
    let l := p * (e k - k) - k - q - 1
    have hc : -↑Real.pi * (a : ℂ) * ((e k : ℤ) + (s : ℂ)) ^ 2 +
        2 * ↑Real.pi * I * ↑t * (e k : ℤ) =
        (-↑Real.pi * ↑a * ((k : ℂ) + ↑s) ^ 2 + 2 * ↑Real.pi * I * ↑t * (k : ℂ)) +
          (↑l * (2 * ↑Real.pi * I) + ↑Real.pi * I) := by
      dsimp only [s, t, l]
      rw [he]
      push_cast
      ring
    change Complex.exp _ = -Complex.exp _
    simp only [hc, Complex.exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I,
      mul_neg, mul_one]
  have hh : (∑' k : ℤ, weight a s t k) = -(∑' k : ℤ, weight a s t k) := by
    calc
      _ = ∑' k : ℤ, weight a s t (e k) := (e.tsum_eq _).symm
      _ = ∑' k : ℤ, -weight a s t k := tsum_congr hw
      _ = _ := tsum_neg
  have hzero : (∑' k : ℤ, weight a s t k) = 0 := by
    linear_combination (1 / 2 : ℂ) * hh
  simpa only [moment, pow_zero, one_mul] using hzero

/-- If the two nearest image phases do not cancel, the real part of the
susceptibility diverges to negative infinity at a half-integer twist. -/
theorem connected_real_tendsto_atBot_half_integer (m s : ℝ) (r : ℤ)
    (hm : 0 < m) (hs : 1 + Complex.exp (2 * ↑Real.pi * I * ↑s) ≠ 0) :
    Tendsto (fun β : ℝ => (connected m β s ((r : ℝ) + 1 / 2)).re) atTop atBot := by
  let u := Complex.exp (2 * ↑Real.pi * I * ↑s)
  have hu : ‖u‖ = 1 := by
    simp [u, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hunit : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hn : 0 < Complex.normSq (1 + u) := Complex.normSq_pos.mpr hs
  have hcoef : u / (1 + u) ^ 2 = ((1 / Complex.normSq (1 + u) : ℝ) : ℂ) := by
    push_cast
    apply (div_eq_div_iff (pow_ne_zero _ hs) (ofReal_ne_zero.mpr hn.ne')).mpr
    rw [← Complex.mul_conj, map_add, map_one]
    linear_combination (1 + u) * hunit
  let c : ℝ := -(1 / Complex.normSq (1 + u)) / (4 * Real.pi ^ 2 * m ^ 2)
  have hc : c < 0 := by
    dsimp [c]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr hn)) (by positivity)
  have hlim := (connected_scaled_tendsto_half_integer m s r hm hs).2
  change Tendsto _ _ (𝓝 (-(u / (1 + u) ^ 2) / _)) at hlim
  rw [hcoef] at hlim
  have hcast : Tendsto (fun β : ℝ => connected m β s ((r : ℝ) + 1 / 2) / ↑β)
      atTop (𝓝 (c : ℂ)) := by
    simpa only [c, ofReal_div, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_pow] using hlim
  have hreal : Tendsto (fun β : ℝ =>
      (connected m β s ((r : ℝ) + 1 / 2) / (↑β : ℂ)).re) atTop (𝓝 c) :=
    continuous_re.continuousAt.tendsto.comp hcast
  refine (tendsto_id.atTop_mul_neg hc hreal).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hcancel : (β : ℂ) * (connected m β s ((r : ℝ) + 1 / 2) / ↑β) =
      connected m β s ((r : ℝ) + 1 / 2) := by
    field_simp [ofReal_ne_zero.mpr hβ.ne']
  change β * (connected m β s ((r : ℝ) + 1 / 2) / (↑β : ℂ)).re = _
  rw [← re_ofReal_mul, hcancel]

/-- The two leading Fourier images cancel precisely at half-integer endpoint shift. -/
theorem leading_phases_cancel_iff (s : ℝ) :
    1 + Complex.exp (2 * ↑Real.pi * I * ↑s) = 0 ↔
      ∃ q : ℤ, s = (q : ℝ) + 1 / 2 := by
  rw [add_eq_zero_iff_eq_neg', ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro q
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp [Complex.mul_im, Complex.mul_re] at him
    have hzero : Real.pi * (2 * s - (2 * (q : ℝ) + 1)) = 0 := by
      linear_combination him
    have := (mul_eq_zero.mp hzero).resolve_left Real.pi_ne_zero
    linarith
  · intro h
    rw [h]
    push_cast
    ring

def poisson_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-02"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorPoisson.poisson"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 161
    lineEnd := 164
  }
  signedBy := ⟨"Jorge-Alda", "GPT-6.2-Sol", .medium⟩

end LeanHEP.Topics.StrongCP.RotorPoisson
