/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_92

/-!
# Relative fluctuations at varying integer charge

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L2176–2183, EQ-19.
Signed by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra.

For t > 0 in the conditioned Poisson model let r = I_d(2t)/I_{d−1}(2t).
The recurrence and positivity of the variance bound the scaled difference
A = t(r_d − r_{d+1}) between zero and one. A Riccati equation controls the
relative error in approximating t times the relative variance by r³/(1+r²).
The error bound holds simultaneously for all integer orders when t ≥ 1.
For t → ∞ the fixed-charge leading law persists exactly for d/t → 0.
A finite signed slope gives the profile below. In the two superlinear regimes
the correct scales differ because the mean in the denominator counts the first
member of a pair of nonnegative integers with difference d.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_100

noncomputable section

open Filter LeanHEP.Topics.StrongCP.Extensions.T001_92
open scoped Topology

def ratio (d : ℤ) (t : ℝ) : ℝ := besselRatio d (2*t)

def gap (d : ℤ) (t : ℝ) : ℝ := t * ratio d t + d - t / ratio d t

def err (d : ℤ) (t : ℝ) : ℝ := gap d t * (1 + 1 / ratio d t ^ 2) - 1

lemma ratio_pos (d : ℤ) {t : ℝ} (ht : 0 < t) : 0 < ratio d t :=
  besselRatio_pos d (by positivity)

lemma scaled_var (d : ℤ) {t : ℝ} (ht : 0 < t) :
    t * relVar d t = gap d t * ratio d t := by
  rw [relVar_eq_ratio d ht]
  have hr := ratio_pos d ht
  change t * (ratio d t ^ 2 + d / t * ratio d t - 1) = _
  unfold gap
  field_simp

lemma gap_pos (d : ℤ) {t : ℝ} (ht : 0 < t) : 0 < gap d t := by
  apply pos_of_mul_pos_left _ (ratio_pos d ht).le
  rw [← scaled_var d ht]
  exact mul_pos ht (relVar_pos d ht)

lemma ratio_step (d : ℤ) {t : ℝ} (ht : 0 < t) :
    t / ratio d t = d + t * ratio (d+1) t := by
  have hp := besselI_pos d (show 0 < 2*t by positivity)
  have hm := besselI_pos (d-1) (show 0 < 2*t by positivity)
  have h := besselI_recurrence d (show 0 < 2*t by positivity)
  unfold ratio besselRatio
  rw [show d + 1 - 1 = d by omega]
  field_simp at h ⊢
  linarith

lemma gap_eq (d : ℤ) {t : ℝ} (ht : 0 < t) :
    gap d t = t * (ratio d t - ratio (d+1) t) := by
  rw [gap, ratio_step d ht]
  ring

lemma gap_step (d : ℤ) {t : ℝ} (ht : 0 < t) :
    gap d t = ratio d t * ratio (d+1) t * (1 - gap (d+1) t) := by
  rw [gap_eq d ht, gap]
  push_cast
  have h := ratio_step d ht
  have hr := ratio_pos d ht
  have hs := ratio_pos (d+1) ht
  rw [show t * ratio (d+1) t = t / ratio d t - d by linarith]
  field_simp
  ring

lemma gap_lt_one (d : ℤ) {t : ℝ} (ht : 0 < t) : gap d t < 1 := by
  have h := gap_pos (d-1) ht
  rw [gap_step _ ht, sub_add_cancel] at h
  exact sub_pos.mp (pos_of_mul_pos_right h (mul_pos (ratio_pos _ ht) (ratio_pos _ ht)).le)

lemma gap_div_sq (d : ℤ) {t : ℝ} (ht : 0 < t) : gap d t / ratio d t ^ 2 < 1 := by
  have h := gap_pos d ht
  rw [gap_eq d ht] at h
  have hs := sub_pos.mp (pos_of_mul_pos_right h ht.le)
  rw [div_lt_iff₀ (by exact sq_pos_of_pos (ratio_pos d ht)), one_mul, gap_step d ht, sq]
  exact lt_trans (mul_lt_of_lt_one_right (mul_pos (ratio_pos d ht) (ratio_pos (d+1) ht))
    (sub_lt_self _ (gap_pos _ ht))) (mul_lt_mul_of_pos_left hs (ratio_pos d ht))

lemma ratio_deriv (d : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ratio d) (ratio d t / t * (1 - 2*gap d t)) t := by
  have h := (hasDerivAt_besselRatio d (show 0 < 2*t by positivity)).comp t
    ((hasDerivAt_id' t).const_mul 2)
  have hr := ratio_pos d ht
  unfold gap ratio at *
  convert h using 1
  · rfl
  field_simp
  ring

lemma gap_deriv (d : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gap d) (-2 * ratio d t * err d t) t := by
  have h := ratio_deriv d ht
  have hr := ratio_pos d ht
  have hi := hasDerivAt_id' t
  convert ((hi.mul h).add_const (d : ℝ)).sub (hi.div h hr.ne') using 1
  · rfl
  unfold err
  field_simp
  ring

def forcing (d : ℤ) (t : ℝ) : ℝ := -2 * (gap d t / ratio d t ^ 2) * (1 - 2*gap d t)

lemma error_deriv (d : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => x * err d x)
      ((1 - 2*t*(ratio d t + 1 / ratio d t)) * err d t + forcing d t) t := by
  have hr := ratio_pos d ht
  have h := (hasDerivAt_const t (1 : ℝ)).div ((ratio_deriv d ht).pow 2)
    (pow_ne_zero 2 hr.ne')
  have g := ((gap_deriv d ht).mul (h.const_add 1)).sub_const 1
  convert (hasDerivAt_id' t).mul g using 1
  · rfl
  unfold forcing err
  simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  field_simp
  ring


lemma forcing_bound (d : ℤ) {t : ℝ} (ht : 0 < t) : |forcing d t| ≤ 2 := by
  have ha := gap_pos d ht
  have hb := gap_lt_one d ht
  have hc := gap_div_sq d ht
  have hp := div_pos ha (sq_pos_of_pos (ratio_pos d ht))
  rw [forcing, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hp]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hc.le (by norm_num : (0 : ℝ) ≤ 2))
    (abs_le.mpr ⟨by linarith, by linarith⟩ : |1 - 2*gap d t| ≤ 1) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

lemma signed_bound (d : ℤ) (s : ℝ) (hs : |s| = 1) :
    ∀ t ≥ 1, s * (t * err d t) - 1 ≤ 0 := by
  apply nonpos_of_barrier (f' := fun t => s *
    ((1 - 2*t*(ratio d t + 1 / ratio d t)) * err d t + forcing d t))
  · intro x hx
    exact ((error_deriv d (by linarith : 0 < x)).const_mul s).sub_const 1
  · have he : |err d 1| ≤ 1 := by
      have ha := gap_pos d one_pos
      have hb := gap_lt_one d one_pos
      have hc := gap_div_sq d one_pos
      have hp := div_pos ha (sq_pos_of_pos (ratio_pos d one_pos))
      rw [err, mul_add, mul_one, ← mul_div_assoc, mul_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [one_mul, sub_nonpos]
    apply le_trans (le_abs_self _)
    rwa [abs_mul, hs, one_mul]
  · intro x hx h
    have hx' : 0 < x := by linarith
    have hr := ratio_pos d hx'
    have hsum : 2 ≤ ratio d x + 1 / ratio d x := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hr]
      nlinarith [sq_nonneg (ratio d x - 1)]
    have he : 1 ≤ x * (s * err d x) := by linarith
    have hp : 0 < s * err d x := pos_of_mul_pos_right (by linarith : 0 < x * (s * err d x)) hx'.le
    have hf : s * forcing d x ≤ 2 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul, hs, one_mul]
      exact forcing_bound d hx'
    have h1 := mul_le_mul_of_nonneg_right hx hp.le
    have h2 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ x * (s * err d x) by linarith)
    linarith

/-- Uniform in the integer index. The error is relative to r³/(1+r²). -/
theorem uniform_error (d : ℤ) {t : ℝ} (ht : 1 ≤ t) : |err d t| ≤ 1 / t := by
  rw [le_div_iff₀ (by linarith : 0 < t), mul_comm, ← abs_of_pos (by linarith : 0 < t),
    ← abs_mul, abs_of_pos (by linarith : 0 < t), abs_le]
  constructor <;> linarith [signed_bound d 1 (by norm_num) t ht,
    signed_bound d (-1) (by norm_num) t ht]


/-- The order can vary arbitrarily with the sequence index. -/
theorem controls (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    (∀ᶠ n in atTop, 0 < ratio (d n) (t n)) ∧
    Tendsto (fun n => ratio (d n) (t n) + (d n : ℝ) / t n - 1 / ratio (d n) (t n))
      atTop (𝓝 0) ∧
    Tendsto (fun n => t n * relVar (d n) (t n) *
      (1 + 1 / ratio (d n) (t n) ^ 2) / ratio (d n) (t n)) atTop (𝓝 1) := by
  have hz : Tendsto (fun n => 1 / t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  refine ⟨(ht.eventually (eventually_gt_atTop 0)).mono fun n hn => ratio_pos _ hn, ?_, ?_⟩
  · apply squeeze_zero_norm' _ hz
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    rw [Real.norm_eq_abs, show ratio (d n) (t n) + (d n : ℝ) / t n -
        1 / ratio (d n) (t n) = gap (d n) (t n) / t n by
      have hr := ratio_pos (d n) hn
      unfold gap
      field_simp]
    rw [abs_of_pos (div_pos (gap_pos _ hn) hn)]
    exact div_le_div_of_nonneg_right (gap_lt_one _ hn).le hn.le
  · have he : Tendsto (fun n => err (d n) (t n)) atTop (𝓝 0) := by
      apply squeeze_zero_norm' _ hz
      filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
      rw [Real.norm_eq_abs]
      exact uniform_error _ hn
    have hl := he.add_const 1
    rw [zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    have hr := ratio_pos (d n) hn
    simp only [err, sub_add_cancel, scaled_var _ hn]
    field_simp

/-- Value of the cubic quotient at the positive root of `z^2 + a*z = 1`. -/
noncomputable def profile (a : ℝ) : ℝ :=
  let z := (Real.sqrt (a ^ 2 + 4) - a) / 2
  z ^ 3 / (1 + z ^ 2)

theorem profile_zero : profile 0 = 1 / 2 := by
  have hs : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  norm_num [profile, hs]

theorem cubic_factor {x : ℝ} (hx : 0 < x) (t : ℝ) :
    x ^ 3 / (1 + x ^ 2) * (t * (1 + 1 / x ^ 2) / x) = t := by
  field_simp
  ring

theorem finite_aux (u r y : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (he : Tendsto (fun n => r n + u n - 1 / r n) atTop (𝓝 0))
    (hy : Tendsto (fun n => y n * (1 + 1 / r n ^ 2) / r n) atTop (𝓝 1))
    {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    Tendsto y atTop (𝓝 (profile a)) := by
  have hd : Tendsto (fun n => 1 / r n - r n) atTop (𝓝 a) := by
    have hl := hu.sub he
    rw [sub_zero] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    ring
  let z := (Real.sqrt (a ^ 2 + 4) - a) / 2
  have hz : Tendsto r atTop (𝓝 z) := by
    refine ((((hd.pow 2).add_const 4).sqrt.sub hd).div_const 2).congr' ?_
    filter_upwards [hr] with n hn
    have hs : (1 / r n - r n) ^ 2 + 4 = (r n + 1 / r n) ^ 2 := by
      field_simp
      ring
    simp only [hs, Real.sqrt_sq (show 0 ≤ r n + 1 / r n by positivity)]
    ring
  have hq := (hz.pow 3).div ((hz.pow 2).const_add 1) (by positivity)
  have hl := hq.mul hy
  rw [mul_one] at hl
  exact hl.congr' (hr.mono fun n hn => cubic_factor hn (y n))

/-- The doubled deviation factors as x − 1 times a factor of at least one for x > 0. -/
theorem cubic_deviation {x : ℝ} (hx : 0 < x) :
    |x - 1| ≤ 2 * |x ^ 3 / (1 + x ^ 2) - 1 / 2| := by
  have hf : 2 * (x ^ 3 / (1 + x ^ 2) - 1 / 2) =
      (x - 1) * ((2 * x ^ 2 + x + 1) / (1 + x ^ 2)) := by
    field_simp
    ring
  have hb : 1 ≤ (2 * x ^ 2 + x + 1) / (1 + x ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  nth_rw 1 [← abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  rw [← abs_mul, hf, abs_mul,
    abs_of_pos (lt_of_lt_of_le zero_lt_one hb)]
  exact le_mul_of_one_le_right (abs_nonneg _) hb

theorem converse_aux (u r y : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (he : Tendsto (fun n => r n + u n - 1 / r n) atTop (𝓝 0))
    (hy : Tendsto (fun n => y n * (1 + 1 / r n ^ 2) / r n) atTop (𝓝 1))
    (h : Tendsto y atTop (𝓝 (1 / 2))) :
    Tendsto u atTop (𝓝 0) := by
  have hq : Tendsto (fun n => r n ^ 3 / (1 + r n ^ 2)) atTop (𝓝 (1 / 2)) := by
    have hl := h.div hy one_ne_zero
    rw [div_one] at hl
    refine hl.congr' ?_
    filter_upwards [hr, hy.eventually_ne one_ne_zero] with n hn hn'
    exact (div_eq_iff hn').mpr (cubic_factor hn (y n)).symm
  have h₁ : Tendsto r atTop (𝓝 1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (hr.mono fun n hn => cubic_deviation hn) ?_
    simpa only [sub_self, abs_zero, mul_zero] using
      ((hq.sub_const (1 / 2)).abs.const_mul 2)
  have hinv : Tendsto (fun n => 1 / r n) atTop (𝓝 (1 / 1)) :=
    tendsto_const_nhds.div h₁ one_ne_zero
  have hl := (he.sub h₁).add hinv
  norm_num only [div_one, zero_sub, neg_add_cancel] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  ring

theorem positive_tail_aux (u r y : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (he : Tendsto (fun n => r n + u n - 1 / r n) atTop (𝓝 0))
    (hy : Tendsto (fun n => y n * (1 + 1 / r n ^ 2) / r n) atTop (𝓝 1))
    (hu : Tendsto u atTop atTop) :
    Tendsto (fun n => u n ^ 3 * y n) atTop (𝓝 1) := by
  have hi : Tendsto r⁻¹ atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hu.atTop_add he.neg)
    filter_upwards [hr] with n hn
    simp only [Pi.inv_apply, one_div]
    linarith
  have hz : Tendsto r atTop (𝓝 0) := by simpa using hi.inv_tendsto_atTop
  have hur : Tendsto (fun n => u n * r n) atTop (𝓝 1) := by
    have h := ((he.sub hz).mul hz).add_const 1
    norm_num at h
    refine h.congr' ?_
    filter_upwards [hr] with n hn
    field_simp
    ring
  have h := ((hur.pow 3).mul hy).div ((hz.pow 2).const_add 1) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hr] with n hn
  simp only [Pi.div_apply]
  field_simp
  ring

theorem negative_tail_aux (u r y : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (he : Tendsto (fun n => r n + u n - 1 / r n) atTop (𝓝 0))
    (hy : Tendsto (fun n => y n * (1 + 1 / r n ^ 2) / r n) atTop (𝓝 1))
    (hu : Tendsto u atTop atBot) :
    Tendsto (fun n => y n / (-u n)) atTop (𝓝 1) := by
  have ht : Tendsto r atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_neg_atBot_atTop.comp hu).atTop_add he)
    filter_upwards [hr] with n hn
    simp only [Function.comp_apply]
    linarith [one_div_pos.mpr hn]
  have hi : Tendsto (fun n => 1 / r n) atTop (𝓝 0) := by
    simp only [one_div]
    exact ht.inv_tendsto_atTop
  have hur : Tendsto (fun n => -u n / r n) atTop (𝓝 1) := by
    have h := ((he.add hi).mul hi).const_sub 1
    norm_num at h
    refine h.congr' ?_
    filter_upwards [hr] with n hn
    field_simp
    ring
  have h := hy.div (((hi.pow 2).const_add 1).mul hur) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [hr, hu.eventually (eventually_lt_atBot 0)] with n hn un
  simp only [Pi.div_apply]
  field_simp [un.ne]

/-! ## Moving charge in the conditioned Poisson model -/

/-- As t → +∞ with d/t tending to a finite real number, t times the relative variance
tends to the profile at that number. -/
theorem finite_slope (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {a : ℝ} (ha : Tendsto (fun n => (d n : ℝ) / t n) atTop (𝓝 a)) :
    Tendsto (fun n => t n * relVar (d n) (t n)) atTop (𝓝 (profile a)) := by
  obtain ⟨hr, he, hy⟩ := controls d ht
  exact finite_aux _ _ _ hr he hy ha

/-- No limit of the charge density is assumed in the forward implication. -/
theorem fixed_law_iff (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => t n * relVar (d n) (t n)) atTop (𝓝 (1/2)) ↔
    Tendsto (fun n => (d n : ℝ) / t n) atTop (𝓝 0) := by
  obtain ⟨hr, he, hy⟩ := controls d ht
  exact ⟨converse_aux _ _ _ hr he hy, fun h => by
    simpa only [profile_zero] using finite_slope d ht h⟩

/-- As t → +∞ with d/t tending to positive infinity the leading relative variance is t²/d³. -/
theorem positive_superlinear (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hu : Tendsto (fun n => (d n : ℝ) / t n) atTop atTop) :
    Tendsto (fun n => (d n : ℝ) ^ 3 / t n ^ 2 * relVar (d n) (t n)) atTop (𝓝 1) := by
  obtain ⟨hr, he, hy⟩ := controls d ht
  refine (positive_tail_aux _ _ _ hr he hy hu).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  field_simp

/-- As t → +∞ with d/t tending to negative infinity the leading relative variance is |d|/t². -/
theorem negative_superlinear (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hu : Tendsto (fun n => (d n : ℝ) / t n) atTop atBot) :
    Tendsto (fun n => t n ^ 2 / (-(d n : ℝ)) * relVar (d n) (t n)) atTop (𝓝 1) := by
  obtain ⟨hr, he, hy⟩ := controls d ht
  refine (negative_tail_aux _ _ _ hr he hy hu).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  rw [← neg_div, div_div_eq_mul_div]
  ring

/-- At d = n² and t = n the relative standard deviation is asymptotic to n⁻².
This strengthens the vanishing scaled fluctuation in R001-92. -/
theorem quadratic_charge :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * relStd ((n : ℤ) ^ 2) n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (((n : ℤ) ^ 2 : ℤ) : ℝ) / n) atTop atTop := by
    refine ht.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    push_cast
    field_simp
  have h := (positive_superlinear (fun n => (n : ℤ)^2) ht hu).sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [relStd, Int.cast_pow, Int.cast_natCast]
  rw [Real.sqrt_mul (by positivity), show ((n : ℝ)^2)^3 / (n : ℝ)^2 = ((n : ℝ)^2)^2 by
    field_simp, Real.sqrt_sq (by positivity)]

/-! ## Comparison with the printed square root at L2182 -/

/-- For t ≥ 4, a uniform strict separation from the printed squared prediction, even when
the positive integer charge varies. -/
theorem printed_bound {d : ℤ} (hd : 0 < d) {t : ℝ} (ht : 4 ≤ t) :
    t * relVar d t ≤ 5 / 8 := by
  have ht' : 0 < t := by linarith
  have hr := ratio_pos d ht'
  have hu : ratio d t ≤ 1 := by
    have hg := gap_lt_one d ht'
    unfold gap at hg
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    by_contra! h
    have hi : t / ratio d t < t := (div_lt_iff₀ hr).mpr (by nlinarith)
    nlinarith
  have hq : ratio d t ^ 3 / (1 + ratio d t ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg (ratio d t))]
  have herr : err d t + 1 ≤ 5 / 4 := by
    have he := (le_abs_self _).trans (uniform_error d (show 1 ≤ t by linarith))
    linarith [(div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 4) ht)]
  have heq : t * relVar d t = ratio d t ^ 3 / (1 + ratio d t ^ 2) * (err d t + 1) := by
    rw [scaled_var d ht', err, sub_add_cancel]
    field_simp
    ring
  rw [heq]
  calc
    _ ≤ ratio d t ^ 3 / (1 + ratio d t ^ 2) * (5/4) :=
      mul_le_mul_of_nonneg_left herr (by positivity)
    _ ≤ _ := by linarith

/-- Uniform comparison for every positive integer charge once t ≥ 4. -/
theorem printed_separation {d : ℤ} (hd : 0 < d) {t : ℝ} (ht : 4 ≤ t) :
    relStd d t ≤ Real.sqrt (5/8) * Real.sqrt ((d : ℝ) / t) := by
  rw [relStd, ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < t)]
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  linarith [printed_bound hd ht]

/-- For t > 0 at zero or negative charge Lean's real square root returns zero on the
printed input. The actual relative fluctuation is strictly positive. -/
theorem printed_nonpositive {d : ℤ} (hd : d ≤ 0) {t : ℝ} (ht : 0 < t) :
    Real.sqrt ((d : ℝ) / t) = 0 ∧ 0 < relStd d t :=
  ⟨Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hd) ht.le),
    relStd_pos d ht⟩


/-- As t and d both tend to +∞, even with d growing sublinearly, the ratio
of the actual fluctuation to the printed expression tends to zero. -/
theorem printed_ratio_zero (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (hd : Tendsto (fun n => (d n : ℝ)) atTop atTop) :
    Tendsto (fun n => relStd (d n) (t n) / Real.sqrt ((d n : ℝ) / t n)) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => (5 / 8 : ℝ) / d n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  have h := hz.sqrt
  rw [Real.sqrt_zero] at h
  apply squeeze_zero' _ _ h
  · exact Eventually.of_forall fun _ => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  filter_upwards [ht.eventually (eventually_ge_atTop 4),
    hd.eventually (eventually_gt_atTop 0)] with n hn hm
  have hp : 0 < t n := by linarith
  have hq := printed_bound (d := d n) (by exact_mod_cast hm) hn
  rw [relStd, ← Real.sqrt_div (relVar_pos _ hp).le]
  apply Real.sqrt_le_sqrt
  rw [div_div_eq_mul_div, div_le_div_iff₀ hm hm]
  exact mul_le_mul_of_nonneg_right (by rwa [mul_comm]) hm.le

/-- The equivalent fixed-charge law in the paper's standard-deviation units. -/
theorem fixed_std_iff (d : ℕ → ℤ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => Real.sqrt (2*t n) * relStd (d n) (t n)) atTop (𝓝 1) ↔
    Tendsto (fun n => (d n : ℝ) / t n) atTop (𝓝 0) := by
  rw [← fixed_law_iff d ht]
  constructor
  · intro h
    have hl := (h.pow 2).div_const 2
    rw [one_pow] at hl
    refine hl.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    rw [mul_pow, relStd, Real.sq_sqrt (by positivity), Real.sq_sqrt (relVar_pos _ hn).le]
    ring
  · intro h
    have hl := (h.const_mul 2).sqrt
    rw [show (2 : ℝ) * (1/2) = 1 by norm_num, Real.sqrt_one] at hl
    refine hl.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    rw [← mul_assoc, Real.sqrt_mul (by positivity), relStd]

def movingCharge_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-19"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_100.finite_slope"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 2176
    lineEnd := 2183
    latexLabel := some "eq:deltanav"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_100
