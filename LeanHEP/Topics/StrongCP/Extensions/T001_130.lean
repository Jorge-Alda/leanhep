/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_125
import LeanHEP.Common.Provenance

/-!
# Bessel ratios and sector pairings when the tilt depends on the volume

Ai:2020ptm, CPlimits.tex L1219-1224 (ASSUMP-04), L1441-1451 (EQ-07) and L1532-1535 (LIMIT-02).
T001-107 treats fixed rays off the imaginary axis. Here `w(x) = i x e^{-iε(x)}`, `x → +∞`, where
`ε` is an arbitrary function with values in `[0, π/2]` and `x/0 = 0` at zeros of a denominator.

* `scaled_tendsto`: leading asymptotics of `I_k(w)` for fixed `k`, uniform in the closed first quadrant.
* `odd_ratio_iff`: for `n - m` odd, `I_n/I_m` has a finite limit exactly when `x ε(x) → ∞`.
* `even_ratio_iff`: for `n - m` even and `|n| ≠ |m|`, exactly when `x^{3/2} e^{-x sin ε(x)} |I_m| → ∞`.
  `even_ratio_sufficient`: `x² ε(x) → ∞` is enough. `even_ratio_necessary`: it is needed along the
  zeros of `J_m`.
* `ratio_limit_one`: a finite limit can only be `1`.
* `power_odd`, `power_even`: for `ε(x) = c x^{-a}`, `c, a > 0`, the conditions are `a < 1` and `a < 2`.
* `pairing_iff`: the pairing of the normalized cutoff sum has the joint limit `2π f(0)` for every
  `C¹` function `f` of period `2π` exactly when `x ε(x) → ∞`. The same holds for each iterated limit.
* `modeBound_diverges`: the uniform mode bound of T001-107 diverges when also `ε(x) → 0`.
* `axis_pairing_iff`: on the positive imaginary axis with the zeros of `I_0` removed, the continuous
  test functions whose pairing at a fixed cutoff has a finite limit.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Filter MeasureTheory Topology Set LeanHEP
open LeanHEP.Topics.StrongCP.Extensions.T001_97 LeanHEP.Topics.StrongCP.Extensions.T001_102
open LeanHEP.Topics.StrongCP.Extensions.T001_107 LeanHEP.Topics.StrongCP.Extensions.T001_125

noncomputable section

namespace LeanHEP.Topics.StrongCP.Extensions.T001_130

/-! ### Oscillatory integrals -/

section Tools

/-- `e^{z cos t}`. -/
def ker (z : ℂ) (t : ℝ) : ℂ := Complex.exp (z * (Real.cos t : ℂ))

lemma ker_continuous (z : ℂ) : Continuous (ker z) := by
  unfold ker
  fun_prop

lemma norm_ker (z : ℂ) (t : ℝ) : ‖ker z t‖ = Real.exp (z.re * Real.cos t) := by
  rw [ker, Complex.norm_exp, Complex.re_mul_ofReal]

lemma ker_hasDerivAt (z : ℂ) (t : ℝ) :
    HasDerivAt (ker z) (ker z t * (z * -(Real.sin t : ℂ))) t := by
  have h : HasDerivAt (fun t : ℝ => (Real.cos t : ℂ)) (-(Real.sin t : ℂ)) t := by
    simpa using (Real.hasDerivAt_cos t).ofReal_comp
  exact (h.const_mul z).cexp

/-- First-derivative estimate on `[p,q] ⊆ (0,π/2]`. -/
theorem ker_integral_le {z : ℂ} (hz : z ≠ 0) {m p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hq : q ≤ Real.pi / 2) (hm : ∀ t ∈ Icc p q, ‖ker z t‖ ≤ m) :
    ‖∫ t in p..q, ker z t‖ ≤ 2 * m / (‖z‖ * Real.sin p) := by
  have hpi := Real.pi_pos
  have hs (t : ℝ) (ht : t ∈ Icc p q) : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hc (t : ℝ) (ht : t ∈ Icc p q) : 0 ≤ Real.cos t :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hu : uIcc p q = Icc p q := uIcc_of_le hpq
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm p ⟨le_rfl, hpq⟩)
  have cs : ContinuousOn (fun t => Real.cos t / Real.sin t ^ 2) (uIcc p q) := by
    rw [hu]
    exact Real.continuous_cos.continuousOn.div (by fun_prop) fun t ht => (pow_pos (hs t ht) 2).ne'
  have ci : IntervalIntegrable (fun t => Real.cos t / Real.sin t ^ 2) volume p q :=
    cs.intervalIntegrable
  have rint : ∫ t in p..q, Real.cos t / Real.sin t ^ 2 = 1 / Real.sin p - 1 / Real.sin q := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(1 / Real.sin t)) ?_ ci]
    · ring
    · intro t ht
      rw [hu] at ht
      have h := ((Real.hasDerivAt_sin t).inv (hs t ht).ne').neg
      convert h using 1
      · ext
        simp
      · ring
  have cc : ContinuousOn (fun t => ker z t * ((Real.cos t / Real.sin t ^ 2 : ℝ) : ℂ) / z)
      (uIcc p q) :=
    ((ker_continuous z).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn cs)).div_const _
  have key : ∫ t in p..q, (ker z t + ker z t * ((Real.cos t / Real.sin t ^ 2 : ℝ) : ℂ) / z) =
      ker z p / (z * Real.sin p) - ker z q / (z * Real.sin q) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => -(ker z t / (z * Real.sin t)))]
    · ring
    · intro t ht
      rw [hu] at ht
      have s0 : (Real.sin t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hs t ht).ne'
      have hd : HasDerivAt (fun t : ℝ => z * (Real.sin t : ℂ)) (z * (Real.cos t : ℂ)) t :=
        (Real.hasDerivAt_sin t).ofReal_comp.const_mul z
      have h := ((ker_hasDerivAt z t).div hd (mul_ne_zero hz s0)).neg
      convert h using 1
      rw [Complex.ofReal_div, Complex.ofReal_pow]
      field_simp
      ring
    · exact ((ker_continuous z).continuousOn.add cc).intervalIntegrable
  rw [intervalIntegral.integral_add ((ker_continuous z).intervalIntegrable _ _)
    cc.intervalIntegrable] at key
  have b1 : ‖∫ t in p..q, ker z t * ((Real.cos t / Real.sin t ^ 2 : ℝ) : ℂ) / z‖ ≤
      m / ‖z‖ * (1 / Real.sin p - 1 / Real.sin q) := by
    rw [← rint, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le hpq (Eventually.of_forall fun t ht => ?_)
      (ci.const_mul _)
    have ht' : t ∈ Icc p q := ⟨ht.1.le, ht.2⟩
    have h0 : 0 ≤ Real.cos t / Real.sin t ^ 2 := div_nonneg (hc t ht') (by positivity)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hm t ht') nz.le) h0
  have b2 (t : ℝ) (ht : t ∈ Icc p q) :
      ‖ker z t / (z * Real.sin t)‖ ≤ m / ‖z‖ * (1 / Real.sin t) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hs t ht).le, div_mul_div_comm,
      mul_one]
    exact div_le_div_of_nonneg_right (hm t ht) (mul_pos nz (hs t ht)).le
  have e : ∫ t in p..q, ker z t = ker z p / (z * Real.sin p) - ker z q / (z * Real.sin q) -
      ∫ t in p..q, ker z t * ((Real.cos t / Real.sin t ^ 2 : ℝ) : ℂ) / z := by
    rw [← key]
    ring
  calc ‖∫ t in p..q, ker z t‖ ≤ ‖ker z p / (z * Real.sin p)‖ + ‖ker z q / (z * Real.sin q)‖ +
        ‖∫ t in p..q, ker z t * ((Real.cos t / Real.sin t ^ 2 : ℝ) : ℂ) / z‖ := by
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ m / ‖z‖ * (1 / Real.sin p) + m / ‖z‖ * (1 / Real.sin q) +
        m / ‖z‖ * (1 / Real.sin p - 1 / Real.sin q) :=
      add_le_add (add_le_add (b2 p ⟨le_rfl, hpq⟩) (b2 q ⟨hpq, le_rfl⟩)) b1
    _ = _ := by
      have := (hs p ⟨le_rfl, hpq⟩).ne'
      field_simp
      ring

/-- `∫_u^{π/2} e^{z cos t} dt`. -/
def tail (z : ℂ) (u : ℝ) : ℂ := ∫ t in u..Real.pi / 2, ker z t

lemma tail_hasDerivAt (z : ℂ) (u : ℝ) : HasDerivAt (tail z) (-ker z u) u :=
  intervalIntegral.integral_hasDerivAt_left ((ker_continuous z).intervalIntegrable _ _)
    ((ker_continuous z).stronglyMeasurableAtFilter _ _) (ker_continuous z).continuousAt

lemma tail_continuous (z : ℂ) : Continuous (tail z) :=
  continuous_iff_continuousAt.mpr fun u => (tail_hasDerivAt z u).continuousAt

lemma tail_le_div {z : ℂ} (hz : z ≠ 0) {m u : ℝ} (h0 : 0 < u) (h1 : u ≤ Real.pi / 2)
    (hm : ∀ t ∈ Icc 0 (Real.pi / 2), ‖ker z t‖ ≤ m) : ‖tail z u‖ ≤ Real.pi * m / (‖z‖ * u) := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, by positivity⟩)
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine (ker_integral_le hz h0 h1 le_rfl fun t ht => hm t ⟨h0.le.trans ht.1, ht.2⟩).trans ?_
  have hs : 2 / Real.pi * u ≤ Real.sin u := Real.mul_le_sin h0.le h1
  have hpi := Real.pi_pos
  calc 2 * m / (‖z‖ * Real.sin u) ≤ 2 * m / (‖z‖ * (2 / Real.pi * u)) := by gcongr
    _ = _ := by field_simp

lemma tail_le_sqrt {z : ℂ} (hz : z ≠ 0) {m u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ Real.pi / 2)
    (hm : ∀ t ∈ Icc 0 (Real.pi / 2), ‖ker z t‖ ≤ m) : ‖tail z u‖ ≤ 5 * m / √‖z‖ := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, by positivity⟩)
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have sz : 0 < √‖z‖ := Real.sqrt_pos.mpr nz
  have ss : √‖z‖ * √‖z‖ = ‖z‖ := Real.mul_self_sqrt nz.le
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / √‖z‖ := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; positivity
  have triv (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
      ‖∫ t in a..b, ker z t‖ ≤ m * (b - a) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := m)
      (f := ker z) fun t ht => by
        rw [uIoc_of_le hab] at ht
        exact hm t ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    rwa [abs_of_nonneg (by linarith)] at this
  have big (v : ℝ) (hv : d ≤ v) (hv1 : v ≤ Real.pi / 2) : ‖tail z v‖ ≤ 4 * m * d := by
    refine (tail_le_div hz (d0.trans_le hv) hv1 hm).trans ?_
    calc Real.pi * m / (‖z‖ * v) ≤ 4 * m / (‖z‖ * d) := by gcongr
      _ = 4 * m * d := by
        rw [hd]
        nth_rw 1 [← ss]
        field_simp
  have fin : 5 * m / √‖z‖ = 5 * m * d := by rw [hd]; ring
  rw [fin]
  have md : 0 ≤ m * d := by positivity
  rcases le_total d u with h | h
  · linarith [big u h h1]
  rcases le_total d (Real.pi / 2) with h' | h'
  · have e : tail z u = (∫ t in u..d, ker z t) + tail z d :=
      (intervalIntegral.integral_add_adjacent_intervals ((ker_continuous z).intervalIntegrable _ _)
        ((ker_continuous z).intervalIntegrable _ _)).symm
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := triv u d h0 h h'
    have h2 : m * (d - u) ≤ m * d := by gcongr; linarith
    linarith [big d le_rfl h']
  · have := triv u _ h0 h1 le_rfl
    have h2 : m * (Real.pi / 2 - u) ≤ m * d := by gcongr; linarith
    unfold tail
    linarith

/-- Interpolation of the two bounds, square integrable in `u`. -/
lemma tail_le_rpow {z : ℂ} (hz : z ≠ 0) {m u : ℝ} (h0 : 0 < u) (h1 : u ≤ Real.pi / 2)
    (hm : ∀ t ∈ Icc 0 (Real.pi / 2), ‖ker z t‖ ≤ m) :
    ‖tail z u‖ ≤ 5 * (m * ‖z‖ ^ (-(2 / 3) : ℝ)) * u ^ (-(1 / 3) : ℝ) := by
  have m0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, by positivity⟩)
  have nz : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have e1 : (‖z‖ ^ (-(2 / 3) : ℝ)) ^ 3 = (‖z‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul nz.le, ← Real.rpow_natCast, ← Real.rpow_neg nz.le]
    norm_num
  have e2 : (u ^ (-(1 / 3) : ℝ)) ^ 3 = u⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg_one]
    norm_num
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) ?_
  have b1 := tail_le_sqrt hz h0.le h1 hm
  have b2 := tail_le_div hz h0 h1 hm
  have hpi4 := Real.pi_lt_four
  have ss : √‖z‖ ^ 2 = ‖z‖ := Real.sq_sqrt nz.le
  calc ‖tail z u‖ ^ 3 = ‖tail z u‖ ^ 2 * ‖tail z u‖ := by ring
    _ ≤ (5 * m / √‖z‖) ^ 2 * (Real.pi * m / (‖z‖ * u)) := by gcongr
    _ ≤ (5 * m / √‖z‖) ^ 2 * (5 * m / (‖z‖ * u)) := by gcongr; linarith
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, e1, e2, div_pow, ss]
      field_simp

/-- Integration by parts against `tail`. -/
lemma ker_by_parts (z : ℂ) {k k' : ℝ → ℂ} (hk : ∀ t, HasDerivAt k (k' t) t) (hc : Continuous k') :
    ∫ t in (0 : ℝ)..Real.pi / 2, k t * ker z t =
      k 0 * tail z 0 + ∫ t in (0 : ℝ)..Real.pi / 2, k' t * tail z t := by
  have hkc : Continuous k := continuous_iff_continuousAt.mpr fun t => (hk t).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := Real.pi / 2)
    (fun t _ => hk t) (fun t _ => tail_hasDerivAt z t) (hc.intervalIntegrable _ _)
    ((ker_continuous z).neg.intervalIntegrable _ _)
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  have h0 : tail z (Real.pi / 2) = 0 := intervalIntegral.integral_same
  rw [h0, mul_zero, zero_sub] at h
  linear_combination -h

/-- For `h` of class `C¹` with `h(0) = 0` the integral of `h(t) e^{w cos t}` over `[0,π]` is small
compared with `e^{Re w}/√|w|` when `Re w` is large. The bound uses only `∫ |h'|²`. -/
theorem vanishing_bound {h h' : ℝ → ℂ} (hh : ∀ t, HasDerivAt h (h' t) t) (hc : Continuous h')
    (h0 : h 0 = 0) {B : ℝ} (hB : ∫ t in (0 : ℝ)..Real.pi, ‖h' t‖ ^ 2 ≤ B) {w : ℂ} (hw : w ≠ 0)
    (hr : 0 ≤ w.re) :
    ‖∫ t in (0 : ℝ)..Real.pi, h t * ker w t‖ ≤
      (5 * B + 150) * (Real.exp w.re * ‖w‖ ^ (-(2 / 3) : ℝ) + 1 / √‖w‖) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have sw : 0 < √‖w‖ := Real.sqrt_pos.mpr nw
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have m1 (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : ‖ker w t‖ ≤ Real.exp w.re := by
    rw [norm_ker]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hr (Real.cos_le_one t))
  have m2 (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : ‖ker (-w) t‖ ≤ 1 := by
    rw [norm_ker, Real.exp_le_one_iff, Complex.neg_re, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hr (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1], ht.2⟩))
  have sqi (a b : ℝ) : IntervalIntegrable (fun t => ‖h' t‖ ^ 2) volume a b :=
    (hc.norm.pow 2).intervalIntegrable _ _
  have split2 := intervalIntegral.integral_add_adjacent_intervals (sqi 0 (Real.pi / 2))
    (sqi (Real.pi / 2) Real.pi)
  have p1 : 0 ≤ ∫ t in (0 : ℝ)..Real.pi / 2, ‖h' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  have p2 : 0 ≤ ∫ t in Real.pi / 2..Real.pi, ‖h' t‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = Real.exp w.re * ‖w‖ ^ (-(2 / 3) : ℝ) := ⟨_, rfl⟩
  have L0 : 0 ≤ L := by rw [hL]; positivity
  -- first half
  have f1 : ‖∫ t in (0 : ℝ)..Real.pi / 2, h t * ker w t‖ ≤ L * (B + 150) / 2 := by
    rw [ker_by_parts w hh hc, h0, zero_mul, zero_add]
    have ri : IntervalIntegrable (fun u : ℝ => u ^ (-(2 / 3) : ℝ)) volume 0 (Real.pi / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have rv : ∫ u in (0 : ℝ)..Real.pi / 2, u ^ (-(2 / 3) : ℝ) ≤ 6 := by
      rw [integral_rpow (Or.inl (by norm_num)),
        show (-(2 / 3) : ℝ) + 1 = 1 / 3 by norm_num, Real.zero_rpow (by norm_num), sub_zero]
      have : (Real.pi / 2) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (Real.pi / 2) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by
              gcongr
              linarith
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      linarith
    have b : ‖∫ t in (0 : ℝ)..Real.pi / 2, h' t * tail w t‖ ≤
        ∫ t in (0 : ℝ)..Real.pi / 2, L / 2 * (‖h' t‖ ^ 2 + 25 * t ^ (-(2 / 3) : ℝ)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun t ht => ?_) (((sqi _ _).add (ri.const_mul 25)).const_mul _)
      have b := tail_le_rpow hw ht.1 ht.2 m1
      rw [← hL] at b
      have e : t ^ (-(2 / 3) : ℝ) = (t ^ (-(1 / 3) : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]
        norm_num
      rw [norm_mul, e]
      calc ‖h' t‖ * ‖tail w t‖ ≤ ‖h' t‖ * (5 * L * t ^ (-(1 / 3) : ℝ)) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg L0 (sq_nonneg (‖h' t‖ - 5 * t ^ (-(1 / 3) : ℝ)))]
    refine b.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (sqi _ _)
      (ri.const_mul 25), intervalIntegral.integral_const_mul]
    nlinarith
  -- second half
  have e2 : ∫ t in Real.pi / 2..Real.pi, h t * ker w t =
      ∫ t in (0 : ℝ)..Real.pi / 2, h (Real.pi - t) * ker (-w) t := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
      (fun t => h t * ker w t) Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ker, Real.cos_pi_sub]
    push_cast
    ring_nf
  have l1 (a b : ℝ) (hab : a ≤ b) (hb : b - a ≤ 4) : ∫ t in a..b, ‖h' t‖ ≤
      ((∫ t in a..b, ‖h' t‖ ^ 2) + 4) / 2 := by
    have : ∫ t in a..b, ‖h' t‖ ≤ ∫ t in a..b, (‖h' t‖ ^ 2 + 1) / 2 :=
      intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable _ _)
        (((hc.norm.pow 2).add continuous_const).div_const 2 |>.intervalIntegrable _ _)
        fun t _ => by nlinarith [sq_nonneg (‖h' t‖ - 1)]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (sqi _ _)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    linarith
  have hpiv : ‖h Real.pi‖ ≤ (B + 4) / 2 := by
    have e : h Real.pi = ∫ t in (0 : ℝ)..Real.pi, h' t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
        (hc.intervalIntegrable _ _), h0, sub_zero]
    rw [e]
    refine (intervalIntegral.norm_integral_le_integral_norm hpi.le).trans ?_
    linarith [l1 0 Real.pi hpi.le (by linarith)]
  have f2 : ‖∫ t in Real.pi / 2..Real.pi, h t * ker w t‖ ≤ 5 * (B + 4) * (1 / √‖w‖) := by
    have hk (t : ℝ) : HasDerivAt (fun t => h (Real.pi - t)) (-h' (Real.pi - t)) t := by
      have h := (hh (Real.pi - t)).scomp t ((hasDerivAt_id t).const_sub Real.pi)
      rw [neg_one_smul] at h
      exact h
    have cn : Continuous fun t => -h' (Real.pi - t) := (hc.comp (continuous_const.sub continuous_id)).neg
    rw [e2, ker_by_parts (-w) hk cn, sub_zero]
    have nw' : -w ≠ 0 := neg_ne_zero.mpr hw
    have t0 := tail_le_sqrt nw' le_rfl (by linarith) m2
    rw [norm_neg, mul_one] at t0
    have i1 : ‖∫ t in (0 : ℝ)..Real.pi / 2, -h' (Real.pi - t) * tail (-w) t‖ ≤
        (B + 4) / 2 * (5 / √‖w‖) := by
      have : ‖∫ t in (0 : ℝ)..Real.pi / 2, -h' (Real.pi - t) * tail (-w) t‖ ≤
          ∫ t in (0 : ℝ)..Real.pi / 2, ‖h' (Real.pi - t)‖ * (5 / √‖w‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          (Eventually.of_forall fun t ht => ?_)
          (((hc.comp (continuous_const.sub continuous_id)).norm.mul_const _).intervalIntegrable _ _)
        rw [norm_mul, norm_neg]
        have b := tail_le_sqrt nw' ht.1.le ht.2 m2
        rw [norm_neg, mul_one] at b
        gcongr
      refine this.trans ?_
      rw [intervalIntegral.integral_mul_const]
      have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi / 2)
        (fun t => ‖h' t‖) Real.pi
      rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at e
      rw [e]
      gcongr
      linarith [l1 (Real.pi / 2) Real.pi (by linarith) (by linarith)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc ‖h Real.pi‖ * ‖tail (-w) 0‖ + _ ≤ (B + 4) / 2 * (5 / √‖w‖) + (B + 4) / 2 * (5 / √‖w‖) :=
          add_le_add (mul_le_mul hpiv t0 (norm_nonneg _) (by linarith)) i1
      _ = _ := by ring
  have hi (a b : ℝ) : IntervalIntegrable (fun t => h t * ker w t) volume a b :=
    (hhc.mul (ker_continuous w)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (Real.pi / 2)) (hi _ Real.pi)]
  refine (norm_add_le _ _).trans ((add_le_add f1 f2).trans ?_)
  rw [← hL]
  have B0 : 0 ≤ B := by linarith
  have q0 : 0 < 1 / √‖w‖ := by positivity
  nlinarith [mul_nonneg L0 B0, mul_nonneg q0.le B0]

/-- For `Re b ≥ 0`, `b ≠ 0`, the truncated complex Gaussian. -/
theorem gauss_bound {b : ℂ} (hb : b ≠ 0) (hr : 0 ≤ b.re) :
    ‖(∫ r in (0 : ℝ)..1, Complex.exp (-b * (r : ℂ) ^ 2)) - (Real.pi / b) ^ (1 / 2 : ℂ) / 2‖ ≤
      2 / ‖b‖ := by
  have pos (b : ℂ) (hr : 0 < b.re) :
      ‖(∫ r in (0 : ℝ)..1, Complex.exp (-b * (r : ℂ) ^ 2)) - (Real.pi / b) ^ (1 / 2 : ℂ) / 2‖ ≤
        2 / ‖b‖ := by
    have hb : b ≠ 0 := fun h => by simp [h] at hr
    have nb : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have cont : Continuous fun r : ℝ => Complex.exp (-b * (r : ℂ) ^ 2) := by fun_prop
    have ne1 (r : ℝ) : ‖Complex.exp (-b * (r : ℂ) ^ 2)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_pow, Complex.re_mul_ofReal,
        Complex.neg_re]
      nlinarith [mul_nonneg hr.le (sq_nonneg r)]
    have ti (R : ℝ) (hR : 1 ≤ R) :
        ‖∫ r in (1 : ℝ)..R, Complex.exp (-b * (r : ℂ) ^ 2)‖ ≤ 2 / ‖b‖ := by
      have hu : uIcc 1 R = Icc 1 R := uIcc_of_le hR
      have cinv : ContinuousOn (fun r : ℝ => 1 / r ^ 2) (uIcc 1 R) := by
        rw [hu]
        exact continuousOn_const.div (continuous_pow 2).continuousOn fun r hr =>
          (pow_pos (by linarith [hr.1] : 0 < r) 2).ne'
      have rv : ∫ r in (1 : ℝ)..R, 1 / r ^ 2 = 1 - 1 / R := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -r⁻¹) ?_
          cinv.intervalIntegrable]
        · simp
          ring
        · intro r hr
          rw [hu] at hr
          have r0 : r ≠ 0 := by linarith [hr.1]
          convert (hasDerivAt_inv r0).neg using 1
          simp
      have cc : ContinuousOn (fun r : ℝ => Complex.exp (-b * (r : ℂ) ^ 2) *
          ((1 / r ^ 2 : ℝ) : ℂ) / (2 * b)) (uIcc 1 R) :=
        (cont.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn cinv)).div_const _
      have key : ∫ r in (1 : ℝ)..R, (Complex.exp (-b * (r : ℂ) ^ 2) +
          Complex.exp (-b * (r : ℂ) ^ 2) * ((1 / r ^ 2 : ℝ) : ℂ) / (2 * b)) =
          Complex.exp (-b * ((1 : ℝ) : ℂ) ^ 2) / (2 * b * ((1 : ℝ) : ℂ)) -
            Complex.exp (-b * (R : ℂ) ^ 2) / (2 * b * (R : ℂ)) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r : ℝ => -(Complex.exp (-b * (r : ℂ) ^ 2) / (2 * b * (r : ℂ))))]
        · ring
        · intro r hr
          rw [hu] at hr
          have r0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hr.1])
          have d1 : HasDerivAt (fun r : ℝ => (r : ℂ)) 1 r := Complex.ofRealCLM.hasDerivAt
          have d2 := ((d1.pow 2).const_mul (-b)).cexp
          have h := (d2.div (d1.const_mul (2 * b)) (mul_ne_zero (mul_ne_zero two_ne_zero hb) r0)).neg
          convert h using 1
          push_cast
          simp only [Pi.pow_apply]
          field_simp
          ring
        · exact (cont.continuousOn.add cc).intervalIntegrable
      rw [intervalIntegral.integral_add (cont.intervalIntegrable _ _) cc.intervalIntegrable] at key
      have b1 : ‖∫ r in (1 : ℝ)..R, Complex.exp (-b * (r : ℂ) ^ 2) * ((1 / r ^ 2 : ℝ) : ℂ) / (2 * b)‖ ≤
          1 / (2 * ‖b‖) * (1 - 1 / R) := by
        rw [← rv, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.norm_integral_le_of_norm_le hR (Eventually.of_forall fun r hr => ?_)
          (cinv.intervalIntegrable.const_mul _)
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / r ^ 2)]
        calc _ ≤ 1 * (1 / r ^ 2) / (2 * ‖b‖) := by gcongr; exact ne1 r
          _ = _ := by ring
      have b2 (r : ℝ) (hr : 1 ≤ r) : ‖Complex.exp (-b * (r : ℂ) ^ 2) / (2 * b * (r : ℂ))‖ ≤
          1 / (2 * ‖b‖) := by
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg (by linarith : 0 ≤ r)]
        calc _ ≤ 1 / (2 * ‖b‖ * 1) := by gcongr; exact ne1 r
          _ = _ := by ring
      have e := eq_sub_of_add_eq key
      rw [e]
      have b3 : 1 / (2 * ‖b‖) * (1 - 1 / R) ≤ 1 / (2 * ‖b‖) :=
        mul_le_of_le_one_right (by positivity) (by
          have : 0 < 1 / R := by positivity
          linarith)
      calc _ ≤ 1 / (2 * ‖b‖) + 1 / (2 * ‖b‖) + 1 / (2 * ‖b‖) :=
            (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add (b2 1 le_rfl) (b2 R hR))) (b1.trans b3))
        _ ≤ 2 / ‖b‖ := by
          have : 1 / (2 * ‖b‖) = 1 / ‖b‖ / 2 := by field_simp
          have h2 : 2 / ‖b‖ = 2 * (1 / ‖b‖) := by ring
          have h3 : 0 < 1 / ‖b‖ := by positivity
          rw [this, h2]
          linarith
    have hint : IntegrableOn (fun r : ℝ => Complex.exp (-b * (r : ℂ) ^ 2)) (Ioi 0) :=
      (integrable_cexp_neg_mul_sq hr).integrableOn
    have lim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    rw [integral_gaussian_complex_Ioi hr] at lim
    have l2 := (tendsto_const_nhds (x := ∫ r in (0 : ℝ)..1, Complex.exp (-b * (r : ℂ) ^ 2))).sub lim
    refine le_of_tendsto l2.norm ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have e := intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ := volume) 0 1)
      (cont.intervalIntegrable 1 R)
    simp only [id]
    rw [← e, sub_add_cancel_left, norm_neg]
    exact ti R hR
  rcases hr.lt_or_eq with h | h
  · exact pos b h
  -- the imaginary axis, by continuity
  have hsl : Real.pi / b ∈ Complex.slitPlane := by
    right
    have : (b⁻¹).im ≠ 0 := by
      rw [Complex.inv_im]
      refine div_ne_zero (neg_ne_zero.mpr fun h2 => hb ?_) (Complex.normSq_pos.mpr hb).ne'
      exact Complex.ext h.symm h2
    rw [div_eq_mul_inv, Complex.im_ofReal_mul]
    exact mul_ne_zero Real.pi_ne_zero this
  have path : Tendsto (fun d : ℝ => b + d) (𝓝[>] 0) (𝓝 b) := by
    have : Continuous fun d : ℝ => b + (d : ℂ) := by fun_prop
    have h2 := this.tendsto 0
    simp only [Complex.ofReal_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have c1 : Continuous fun b : ℂ => ∫ r in (0 : ℝ)..1, Complex.exp (-b * (r : ℂ) ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have c2 : ContinuousAt (fun b : ℂ => (Real.pi / b) ^ (1 / 2 : ℂ) / 2) b :=
    ((continuousAt_const.div continuousAt_id hb).cpow continuousAt_const hsl).div_const 2
  have c3 : ContinuousAt (fun b : ℂ => 2 / ‖b‖) b :=
    continuousAt_const.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hb)
  refine le_of_tendsto_of_tendsto ((c1.continuousAt.sub c2).norm.tendsto.comp path)
    (c3.tendsto.comp path) ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact pos _ (by
    rw [Complex.add_re, Complex.ofReal_re, ← h, zero_add]
    exact hd)

end Tools

/-! ### Asymptotics uniform up to the imaginary axis -/

section Asymptotics

/-- `π (I_0(w) + I_1(w))`. -/
def plusI (w : ℂ) : ℂ := ∫ t in (0 : ℝ)..Real.pi, (1 + (Real.cos t : ℂ)) * ker w t

/-- `π (I_0(w) - I_1(w))`. -/
def minusI (w : ℂ) : ℂ := ∫ t in (0 : ℝ)..Real.pi, (1 - (Real.cos t : ℂ)) * ker w t

/-- Principal square root of `π/(2w)`. -/
def root (w : ℂ) : ℂ := (Real.pi / (2 * w)) ^ (1 / 2 : ℂ)

lemma pi_bessel (d : ℤ) (w : ℂ) :
    Real.pi * besselIC d w = ∫ t in (0 : ℝ)..Real.pi, ker w t * (Real.cos (d * t) : ℂ) := by
  rw [besselIC, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
  rfl

lemma ker_cos_int (w : ℂ) (d : ℤ) (a b : ℝ) :
    IntervalIntegrable (fun t => ker w t * (Real.cos (d * t) : ℂ)) volume a b :=
  ((ker_continuous w).mul (by fun_prop)).intervalIntegrable _ _

lemma plusI_eq (w : ℂ) : plusI w = Real.pi * besselIC 0 w + Real.pi * besselIC 1 w := by
  rw [pi_bessel, pi_bessel, ← intervalIntegral.integral_add (ker_cos_int w 0 _ _)
    (ker_cos_int w 1 _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_one, one_mul, Complex.ofReal_one]
  ring

lemma minusI_eq (w : ℂ) : minusI w = Real.pi * besselIC 0 w - Real.pi * besselIC 1 w := by
  rw [pi_bessel, pi_bessel, ← intervalIntegral.integral_sub (ker_cos_int w 0 _ _)
    (ker_cos_int w 1 _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Int.cast_zero, zero_mul, Real.cos_zero, Int.cast_one, one_mul, Complex.ofReal_one]
  ring

lemma norm_ker_le {w : ℂ} (hr : 0 ≤ w.re) (t : ℝ) : ‖ker w t‖ ≤ Real.exp w.re := by
  rw [norm_ker]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hr (Real.cos_le_one t))

lemma half_kernel (w : ℂ) : ∫ t in (0 : ℝ)..Real.pi, (Real.cos (t / 2) : ℂ) * ker w t =
    2 * Complex.exp w * ∫ r in (0 : ℝ)..1, Complex.exp (-(2 * w) * (r : ℂ) ^ 2) := by
  have hd (t : ℝ) : HasDerivAt (fun t => Real.sin (t / 2)) (Real.cos (t / 2) / 2) t := by
    have h : HasDerivAt (fun t => Real.sin (t / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
      HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (t / 2)) ((hasDerivAt_id' t).div_const 2)
    rwa [mul_one_div] at h
  have g1 : Continuous fun t : ℝ => Real.cos (t / 2) / 2 := by fun_prop
  have g2 : Continuous fun r : ℝ => Complex.exp (-(2 * w) * (r : ℂ) ^ 2) := by fun_prop
  have h := intervalIntegral.integral_deriv_smul_comp' (a := 0) (b := Real.pi)
    (f := fun t => Real.sin (t / 2)) (f' := fun t => Real.cos (t / 2) / 2)
    (g := fun r : ℝ => Complex.exp (-(2 * w) * (r : ℂ) ^ 2))
    (fun t _ => hd t) g1.continuousOn g2.continuousOn
  simp only [zero_div, Real.sin_zero, Real.sin_pi_div_two] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hc : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, Real.cos_sq'] at this
    linarith
  have he : ker w t = Complex.exp w * Complex.exp (-(2 * w) * (Real.sin (t / 2) : ℂ) ^ 2) := by
    rw [ker, ← Complex.exp_add, hc]
    push_cast
    ring_nf
  change _ = 2 * Complex.exp w * (((Real.cos (t / 2) / 2 : ℝ) : ℂ) *
    Complex.exp (-(2 * w) * ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2))
  rw [he, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

lemma remainder_kernel {w : ℂ} (hw : w ≠ 0) (hr : 0 ≤ w.re) :
    ‖∫ t in (0 : ℝ)..Real.pi, (1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) * ker w t‖ ≤
      2 * Real.exp w.re / ‖w‖ := by
  have hpi := Real.pi_pos
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hu : uIcc 0 Real.pi = Icc 0 Real.pi := uIcc_of_le hpi.le
  have cp (t : ℝ) (ht : t ∈ uIcc 0 Real.pi) : 0 < Real.cos (t / 4) := by
    rw [hu] at ht
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have td (t : ℝ) (ht : t ∈ uIcc 0 Real.pi) :
      HasDerivAt (fun t => Real.tan (t / 4)) (1 / Real.cos (t / 4) ^ 2 / 4) t := by
    have h : HasDerivAt (fun t => Real.tan (t / 4)) (1 / Real.cos (t / 4) ^ 2 * (1 / 4)) t :=
      HasDerivAt.comp (h₂ := Real.tan) t (Real.hasDerivAt_tan (cp t ht).ne')
        ((hasDerivAt_id' t).div_const 4)
    rwa [mul_one_div] at h
  have tc : ContinuousOn (fun t => 1 / Real.cos (t / 4) ^ 2 / 4) (uIcc 0 Real.pi) :=
    (continuousOn_const.div (by fun_prop) fun t ht => (pow_pos (cp t ht) 2).ne').div_const 4
  have ti : ∫ t in (0 : ℝ)..Real.pi, 1 / Real.cos (t / 4) ^ 2 / 4 = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt td tc.intervalIntegrable]
    simp
  have cc : ContinuousOn (fun t => ker w t * ((1 / Real.cos (t / 4) ^ 2 / 4 : ℝ) : ℂ) / w)
      (uIcc 0 Real.pi) :=
    ((ker_continuous w).continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn tc)).div_const _
  have c1 : Continuous fun t : ℝ => (1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) * ker w t :=
    (by fun_prop : Continuous fun t : ℝ => 1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)).mul
      (ker_continuous w)
  have key : ∫ t in (0 : ℝ)..Real.pi, ((1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) * ker w t +
      ker w t * ((1 / Real.cos (t / 4) ^ 2 / 4 : ℝ) : ℂ) / w) = ker w Real.pi / w := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => ker w t * (Real.tan (t / 4) : ℂ) / w)]
    · simp
    · intro t ht
      have h := ((ker_hasDerivAt w t).mul (td t ht).ofReal_comp).div_const w
      convert h using 1
      have e : 1 + Real.cos t - 2 * Real.cos (t / 2) = -(Real.sin t * Real.tan (t / 4)) := by
        have h1 : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
          rw [← Real.cos_two_mul]
          ring_nf
        have h2 : Real.cos (t / 2) = 1 - 2 * Real.sin (t / 4) ^ 2 := by
          have := Real.cos_two_mul (t / 4)
          rw [show 2 * (t / 4) = t / 2 by ring, Real.cos_sq'] at this
          linarith
        have h3 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
          rw [← Real.sin_two_mul]
          ring_nf
        have h4 : Real.sin (t / 2) = 2 * Real.sin (t / 4) * Real.cos (t / 4) := by
          rw [← Real.sin_two_mul]
          ring_nf
        have h5 : Real.tan (t / 4) * Real.cos (t / 4) = Real.sin (t / 4) :=
          Real.tan_mul_cos (cp t ht).ne'
        rw [h3, h4, h1]
        calc 1 + (2 * Real.cos (t / 2) ^ 2 - 1) - 2 * Real.cos (t / 2) =
            2 * Real.cos (t / 2) * (Real.cos (t / 2) - 1) := by ring
          _ = -(4 * Real.sin (t / 4) * Real.cos (t / 2) * Real.sin (t / 4)) := by
            nth_rw 2 [h2]
            ring
          _ = _ := by
            nth_rw 2 [← h5]
            ring
      have e' : (1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) =
          -((Real.sin t : ℂ) * (Real.tan (t / 4) : ℂ)) := by exact_mod_cast e
      rw [e']
      field_simp
    · exact (c1.continuousOn.add cc).intervalIntegrable
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) cc.intervalIntegrable] at key
  rw [eq_sub_of_add_eq key]
  have b1 : ‖∫ t in (0 : ℝ)..Real.pi, ker w t * ((1 / Real.cos (t / 4) ^ 2 / 4 : ℝ) : ℂ) / w‖ ≤
      Real.exp w.re / ‖w‖ := by
    have : ‖∫ t in (0 : ℝ)..Real.pi, ker w t * ((1 / Real.cos (t / 4) ^ 2 / 4 : ℝ) : ℂ) / w‖ ≤
        ∫ t in (0 : ℝ)..Real.pi, Real.exp w.re / ‖w‖ * (1 / Real.cos (t / 4) ^ 2 / 4) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hpi.le (Eventually.of_forall fun t _ => ?_)
        (tc.intervalIntegrable.const_mul _)
      rw [norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.cos (t / 4) ^ 2 / 4), mul_div_right_comm]
      gcongr
      exact norm_ker_le hr t
    rwa [intervalIntegral.integral_const_mul, ti, mul_one] at this
  calc _ ≤ Real.exp w.re / ‖w‖ + Real.exp w.re / ‖w‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ b1)
        rw [norm_div]
        gcongr
        exact norm_ker_le hr _
    _ = _ := by ring

/-- `π(I_0 + I_1) = 2 e^w √(π/(2w))` up to `6 e^{Re w}/|w|`, for `w ≠ 0` in the closed right half-plane. -/
theorem plus_bound {w : ℂ} (hw : w ≠ 0) (hr : 0 ≤ w.re) :
    ‖plusI w - 2 * (Complex.exp w * root w)‖ ≤ 6 * Real.exp w.re / ‖w‖ := by
  have nw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have c1 : Continuous fun t : ℝ => (1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) * ker w t :=
    (by fun_prop : Continuous fun t : ℝ => 1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)).mul
      (ker_continuous w)
  have c2 : Continuous fun t : ℝ => (Real.cos (t / 2) : ℂ) * ker w t :=
    (by fun_prop : Continuous fun t : ℝ => (Real.cos (t / 2) : ℂ)).mul (ker_continuous w)
  have e : plusI w = (∫ t in (0 : ℝ)..Real.pi,
      (1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) * ker w t) +
      2 * ∫ t in (0 : ℝ)..Real.pi, (Real.cos (t / 2) : ℂ) * ker w t := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (c1.intervalIntegrable _ _) ((c2.const_mul 2).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have g := gauss_bound (b := 2 * w) (mul_ne_zero two_ne_zero hw) (by simpa using hr)
  have e2 : plusI w - 2 * (Complex.exp w * root w) = (∫ t in (0 : ℝ)..Real.pi,
      (1 + (Real.cos t : ℂ) - 2 * (Real.cos (t / 2) : ℂ)) * ker w t) +
      4 * Complex.exp w * ((∫ r in (0 : ℝ)..1, Complex.exp (-(2 * w) * (r : ℂ) ^ 2)) -
        (Real.pi / (2 * w)) ^ (1 / 2 : ℂ) / 2) := by
    rw [e, half_kernel, root]
    ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_exp]
  rw [norm_mul, Complex.norm_ofNat] at g
  calc _ ≤ 2 * Real.exp w.re / ‖w‖ + 4 * Real.exp w.re * (2 / (2 * ‖w‖)) :=
        add_le_add (remainder_kernel hw hr) (by gcongr)
    _ = _ := by
      field_simp
      ring

lemma root_sq (w : ℂ) : root w ^ 2 = Real.pi / (2 * w) := by
  have := Complex.cpow_nat_inv_pow (Real.pi / (2 * w)) two_ne_zero
  rw [root, one_div]
  exact_mod_cast this

lemma root_re_nonneg (w : ℂ) : 0 ≤ (root w).re := by
  rw [root, one_div, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

lemma norm_root_sq (w : ℂ) : ‖root w‖ ^ 2 = Real.pi / (2 * ‖w‖) := by
  rw [← norm_pow, root_sq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]

lemma norm_root (w : ℂ) : ‖root w‖ = √(Real.pi / 2) / √‖w‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (root w)), norm_root_sq, ← Real.sqrt_div' _ (norm_nonneg w)]
  congr 1
  rw [div_div]

lemma root_ne {w : ℂ} (hw : w ≠ 0) : root w ≠ 0 := by
  have nw := norm_pos_iff.mpr hw
  rw [← norm_pos_iff, norm_root]
  exact div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr nw)

lemma inv_norm_root_le {w : ℂ} (hw : w ≠ 0) : 1 / ‖root w‖ ≤ √‖w‖ := by
  have nw := norm_pos_iff.mpr hw
  have sw := Real.sqrt_pos.mpr nw
  rw [norm_root, one_div_div]
  refine div_le_self sw.le ?_
  rw [Real.one_le_sqrt]
  linarith [Real.pi_gt_three]

lemma root_im_le {w : ℂ} (hr : 0 ≤ w.re) : |(root w).im| ≤ (root w).re := by
  have h := congrArg Complex.re (root_sq w)
  rw [show (Real.pi : ℂ) / (2 * w) = ((Real.pi / 2 : ℝ) : ℂ) * w⁻¹ by
    push_cast
    rw [div_mul_eq_div_div, div_eq_mul_inv], Complex.re_ofReal_mul, Complex.inv_re, sq,
    Complex.mul_re] at h
  have : 0 ≤ Real.pi / 2 * (w.re / Complex.normSq w) :=
    mul_nonneg (by positivity) (div_nonneg hr (Complex.normSq_nonneg w))
  exact abs_le_of_sq_le_sq (by nlinarith) (root_re_nonneg w)

/-- On the closed right half-plane the root is locally Lipschitz in `π/(2w)`. -/
lemma root_sub_le {v w : ℂ} (hv : v ≠ 0) (h1 : 0 ≤ v.re) (h2 : 0 ≤ w.re) :
    ‖root v - root w‖ ≤ ‖Real.pi / (2 * v) - Real.pi / (2 * w)‖ / ‖root v‖ := by
  have nv := norm_pos_iff.mpr (root_ne hv)
  rw [le_div_iff₀ nv, ← root_sq, ← root_sq, sq_sub_sq, norm_mul, mul_comm]
  gcongr
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  have a1 := abs_le.mp (root_im_le h1)
  have a2 := abs_le.mp (root_im_le h2)
  nlinarith [mul_nonneg (sub_nonneg.mpr a1.2) (sub_nonneg.mpr (neg_le.mp a2.1)),
    mul_nonneg (sub_nonneg.mpr a2.2) (sub_nonneg.mpr (neg_le.mp a1.1)),
    sq_nonneg (root w).re, sq_nonneg (root w).im]

lemma conj_root {c : ℝ} (hc : 0 < c) :
    (starRingEnd ℂ) (root (c * Complex.I)) = Complex.I * root (c * Complex.I) := by
  have h := root_sq (c * Complex.I)
  have e : (Real.pi : ℂ) / (2 * (c * Complex.I)) = ((-(Real.pi / (2 * c)) : ℝ) : ℂ) * Complex.I := by
    have : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  rw [e] at h
  obtain ⟨z, hz⟩ : ∃ z, z = root (c * Complex.I) := ⟨_, rfl⟩
  have p0 : 0 ≤ z.re := hz ▸ root_re_nonneg _
  rw [← hz] at h ⊢
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [sq, Complex.mul_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero] at hre
  rw [sq, Complex.mul_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at him
  have pc : 0 < Real.pi / (2 * c) := by positivity
  have : z.im = -z.re := by
    rcases mul_self_eq_mul_self_iff.mp (sub_eq_zero.mp hre) with h1 | h1
    · nlinarith [mul_nonneg p0 p0]
    · linarith
  apply Complex.ext <;> simp [this]

/-- `e^w π(I_0(w) - I_1(w))`. -/
def phi (w : ℂ) : ℂ := ∫ t in (0 : ℝ)..Real.pi,
  (1 - (Real.cos t : ℂ)) * Complex.exp (w * (1 + (Real.cos t : ℂ)))

lemma phi_eq (w : ℂ) : phi w = Complex.exp w * minusI w := by
  rw [phi, minusI, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ker]
  rw [mul_add, mul_one, Complex.exp_add]
  ring

lemma phi_deriv_eq (w : ℂ) : w * ∫ t in (0 : ℝ)..Real.pi, (1 + (Real.cos t : ℂ)) *
    ((1 - (Real.cos t : ℂ)) * Complex.exp (w * (1 + (Real.cos t : ℂ)))) =
      Complex.exp w * ∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) * ker w t := by
  have c1 : Continuous fun t : ℝ => (Real.cos t : ℂ) * ker w t :=
    (by fun_prop : Continuous fun t : ℝ => (Real.cos t : ℂ)).mul (ker_continuous w)
  have c2 : Continuous fun t : ℝ => (Real.sin t : ℂ) * (ker w t * (w * -(Real.sin t : ℂ))) :=
    (by fun_prop : Continuous fun t : ℝ => (Real.sin t : ℂ)).mul
      ((ker_continuous w).mul (by fun_prop))
  have key : ∫ t in (0 : ℝ)..Real.pi, ((Real.cos t : ℂ) * ker w t +
      (Real.sin t : ℂ) * (ker w t * (w * -(Real.sin t : ℂ)))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => (Real.hasDerivAt_sin t).ofReal_comp.mul (ker_hasDerivAt w t))
      ((c1.add c2).intervalIntegrable _ _)]
    simp
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)] at key
  rw [eq_neg_of_add_eq_zero_left key, ← intervalIntegral.integral_const_mul, ← neg_one_mul,
    ← mul_assoc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hs : (Real.sin t : ℂ) ^ 2 = 1 - (Real.cos t : ℂ) ^ 2 := by exact_mod_cast Real.sin_sq t
  simp only [ker]
  rw [mul_add, mul_one, Complex.exp_add]
  linear_combination (-(w * Complex.exp w * Complex.exp (w * (Real.cos t : ℂ)))) * hs

lemma phi_strip {S c s : ℝ} (hc : 0 < c) (h0 : 0 ≤ s) (hS : s ≤ S) :
    ‖phi (s + c * Complex.I) - phi (c * Complex.I)‖ ≤ 4 * Real.exp (2 * S) / c * S := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℂ, F = fun (x t : ℝ) => (1 - (Real.cos t : ℂ)) *
    Complex.exp (((x : ℝ) + c * Complex.I : ℂ) * (1 + (Real.cos t : ℂ))) := ⟨_, rfl⟩
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => phi (x + c * Complex.I))
      (∫ t in (0 : ℝ)..Real.pi, (1 + (Real.cos t : ℂ)) * F x t) x := by
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := 0) (b := Real.pi) (F := F) (F' := fun x t => (1 + (Real.cos t : ℂ)) * F x t) (x₀ := x)
      (s := Metric.ball x 1) (bound := fun _ => 2 * (2 * Real.exp (2 * (|x| + 1))))
      (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall fun y => (by rw [hF]; fun_prop : Continuous (F y)).aestronglyMeasurable)
      ((by rw [hF]; fun_prop : Continuous (F x)).intervalIntegrable _ _)
      (by rw [hF]; fun_prop : Continuous fun t => (1 + (Real.cos t : ℂ)) * F x t).aestronglyMeasurable
      (Eventually.of_forall fun t _ y hy => ?_) intervalIntegrable_const
      (Eventually.of_forall fun t _ y _ => ?_)).2
    · rw [hF] at h ⊢
      exact h
    · have hy' : y ≤ |x| + 1 := by
        have := (abs_lt.mp (Metric.mem_ball.mp hy)).2
        linarith [le_abs_self x]
      have c1 := Real.cos_le_one t
      have c2 := Real.neg_one_le_cos t
      have n1 : ‖1 + (Real.cos t : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have n2 : ‖1 - (Real.cos t : ℂ)‖ ≤ 2 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      have n3 : ‖Complex.exp ((y + c * Complex.I) * (1 + (Real.cos t : ℂ)))‖ ≤
          Real.exp (2 * (|x| + 1)) := by
        rw [Complex.norm_exp, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.re_mul_ofReal]
        refine Real.exp_le_exp.mpr ?_
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        nlinarith [abs_nonneg x]
      rw [hF]
      simp only [norm_mul]
      gcongr
    · rw [hF]
      have d1 : HasDerivAt (fun y : ℝ => ((y : ℂ) + c * Complex.I) * (1 + (Real.cos t : ℂ)))
          (1 * (1 + (Real.cos t : ℂ))) y :=
        ((Complex.ofRealCLM.hasDerivAt (x := y)).add_const _).mul_const _
      convert (d1.cexp.const_mul (1 - (Real.cos t : ℂ))) using 1
      ring
  have hb (x : ℝ) (hx : x ∈ Ico 0 s) :
      ‖∫ t in (0 : ℝ)..Real.pi, (1 + (Real.cos t : ℂ)) * F x t‖ ≤ 4 * Real.exp (2 * S) / c := by
    have e := phi_deriv_eq (x + c * Complex.I)
    have re : ((x : ℂ) + c * Complex.I).re = x := by simp
    have im : ((x : ℂ) + c * Complex.I).im = c := by simp
    have nc : c ≤ ‖(x : ℂ) + c * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + c * Complex.I)
      rw [im] at this
      exact (le_abs_self c).trans this
    have b : ‖∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) * ker (x + c * Complex.I) t‖ ≤
        Real.exp x * 4 := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
        (C := Real.exp x) (f := fun t => (Real.cos t : ℂ) * ker (x + c * Complex.I) t) fun t _ => by
          have := norm_ker_le (w := (x : ℂ) + c * Complex.I) (by rw [re]; exact hx.1) t
          rw [re] at this
          rw [norm_mul, Complex.norm_real]
          calc _ ≤ 1 * Real.exp x := by gcongr; exact Real.abs_cos_le_one t
            _ = _ := one_mul _
      rw [sub_zero, abs_of_pos Real.pi_pos] at this
      exact this.trans (by gcongr; exact Real.pi_lt_four.le)
    have e' := congrArg norm e
    rw [norm_mul, norm_mul, Complex.norm_exp, re] at e'
    rw [hF, le_div_iff₀ hc, mul_comm]
    calc _ ≤ ‖(x : ℂ) + c * Complex.I‖ * _ := by gcongr
      _ = _ := e'
      _ ≤ Real.exp x * (Real.exp x * 4) := by gcongr
      _ = 4 * Real.exp (2 * x) := by rw [two_mul, Real.exp_add]; ring
      _ ≤ _ := by gcongr; exact hx.2.le.trans hS
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s)
    (fun x _ => (hd x).hasDerivWithinAt) hb s ⟨h0, le_rfl⟩
  rw [Complex.ofReal_zero, zero_add, sub_zero] at h
  exact h.trans (by gcongr)

lemma phi_axis {c : ℝ} (hc : 0 < c) :
    ‖phi (c * Complex.I) - 2 * (Complex.I * root (c * Complex.I))‖ ≤ 6 / c := by
  have h0 : (c * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') Complex.I_ne_zero
  have re : (c * Complex.I : ℂ).re = 0 := by simp
  have hm : minusI (c * Complex.I) = (starRingEnd ℂ) (plusI (c * Complex.I)) := by
    have e1 : (starRingEnd ℂ) (plusI (c * Complex.I)) =
        ∫ t in (0 : ℝ)..Real.pi, (starRingEnd ℂ) ((1 + (Real.cos t : ℂ)) * ker (c * Complex.I) t) := by
      rw [plusI, intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le]
      exact integral_conj.symm
    have e2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := Real.pi)
      (fun t => (1 - (Real.cos t : ℂ)) * ker (c * Complex.I) t) Real.pi
    rw [sub_zero, sub_self] at e2
    rw [e1, minusI, ← e2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [ker, Real.cos_pi_sub, map_mul, map_add, map_one, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_neg]
    ring_nf
  have b := plus_bound h0 re.ge
  rw [re, Real.exp_zero, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_one,
    Real.norm_of_nonneg hc.le] at b
  have e : phi (c * Complex.I) - 2 * (Complex.I * root (c * Complex.I)) = Complex.exp (c * Complex.I) *
      (starRingEnd ℂ) (plusI (c * Complex.I) - 2 * (Complex.exp (c * Complex.I) * root (c * Complex.I))) := by
    rw [phi_eq, hm, map_sub, map_mul, map_mul, conj_root hc, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat, mul_sub]
    have : Complex.exp (c * Complex.I) * Complex.exp (c * -Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    linear_combination (2 * (Complex.I * root (c * Complex.I))) * this
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj]
  exact b

/-- `e^w π(I_0 - I_1) = 2i √(π/(2w))` up to `O_S(1/Im w)` for `0 ≤ Re w ≤ S`, `Im w ≥ 1`. -/
theorem minus_strip {S : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (hS : w.re ≤ S) (hc : 1 ≤ w.im) :
    ‖phi w - 2 * (Complex.I * root w)‖ ≤ (4 * Real.exp (2 * S) * S + 6 + 4 * S) / w.im := by
  have c0 : 0 < w.im := by linarith
  have hw : (w.re : ℂ) + w.im * Complex.I = w := Complex.re_add_im w
  have h1 := phi_strip c0 h0 hS
  rw [hw] at h1
  have h2 := phi_axis c0
  obtain ⟨v, hv⟩ : ∃ v : ℂ, v = w.im * Complex.I := ⟨_, rfl⟩
  rw [← hv] at h1 h2
  have vre : v.re = 0 := by simp [hv]
  have nv : ‖v‖ = w.im := by
    rw [hv, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg c0.le]
  have v0 : v ≠ 0 := norm_pos_iff.mp (nv ▸ c0)
  have w0 : w ≠ 0 := fun h => by simp [h] at c0
  have nw : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have h3 : ‖root v - root w‖ ≤ 2 * S / w.im := by
    refine (root_sub_le v0 vre.ge h0).trans ?_
    have rv : 1 / w.im ≤ ‖root v‖ := by
      rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), norm_root_sq, nv, div_pow, one_pow,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_gt_three]
    have dv : (Real.pi : ℂ) / (2 * v) - Real.pi / (2 * w) = Real.pi / 2 * ((w.re : ℂ) / (v * w)) := by
      have : (w.re : ℂ) = w - v := by rw [hv]; linear_combination hw
      rw [this]
      field_simp
    have S0 : 0 ≤ S := h0.trans hS
    have nd : ‖(Real.pi : ℂ) / (2 * v) - Real.pi / (2 * w)‖ ≤ 2 * (S / (w.im * w.im)) := by
      rw [dv, norm_mul, norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg h0, nv]
      gcongr
      linarith [Real.pi_lt_four]
    calc _ ≤ 2 * (S / (w.im * w.im)) / (1 / w.im) := by gcongr
      _ = _ := by field_simp
  have e : phi w - 2 * (Complex.I * root w) = (phi w - phi v) + (phi v - 2 * (Complex.I * root v)) +
      2 * Complex.I * (root v - root w) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) ?_).trans
    (le_of_eq (?_ : _ + 2 * (2 * S / w.im) = _)))
  · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    gcongr
  · field_simp
    ring

/-- `i e^{-2w}`, the relative size of the second exponential in `I_0(w)`. -/
def second (w : ℂ) : ℂ := Complex.I * Complex.exp (-(2 * w))

lemma norm_second (w : ℂ) : ‖second w‖ = Real.exp (-(2 * w.re)) := by
  rw [second, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  simp

/-- `π I_d(w) e^{-w} / √(π/(2w))`. -/
def scaled (d : ℤ) (w : ℂ) : ℂ := Real.pi * besselIC d w * Complex.exp (-w) / root w

lemma norm_scaled {d : ℤ} {w : ℂ} : ‖scaled d w‖ =
    √(2 * Real.pi) * (√‖w‖ * Real.exp (-w.re) * ‖besselIC d w‖) := by
  have hpi := Real.pi_pos
  have h1 : √(2 * Real.pi) * √(Real.pi / 2) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (Real.pi / 2) = Real.pi ^ 2 by ring,
      Real.sqrt_sq hpi.le]
  have h2 : 0 < √(Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  rw [scaled, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le,
    Complex.norm_exp, Complex.neg_re, norm_root, div_div_eq_mul_div, div_eq_iff h2.ne']
  linear_combination (-(√‖w‖ * Real.exp (-w.re) * ‖besselIC d w‖)) * h1

/-- `|w| → ∞` in the closed right half-plane. -/
def rightHalf : Filter ℂ := Bornology.cobounded ℂ ⊓ 𝓟 {w | 0 ≤ w.re}

/-- `|w| → ∞` in the closed first quadrant. -/
def quadrant : Filter ℂ := Bornology.cobounded ℂ ⊓ 𝓟 {w | 0 ≤ w.re ∧ 0 ≤ w.im}

lemma quadrant_le : quadrant ≤ rightHalf :=
  inf_le_inf_left _ (principal_mono.mpr fun _ h => h.1)

lemma norm_tendsto_rightHalf : Tendsto (fun w : ℂ => ‖w‖) rightHalf atTop :=
  tendsto_norm_cobounded_atTop.mono_left inf_le_left

lemma ev_rightHalf : ∀ᶠ w in rightHalf, w ≠ 0 ∧ 0 ≤ w.re := by
  filter_upwards [norm_tendsto_rightHalf.eventually_gt_atTop 0,
    mem_inf_of_right (mem_principal_self _)] with w h1 h2
  exact ⟨norm_pos_iff.mp h1, h2⟩

/-- `e^{-w} π(I_0 + I_1)/√(π/(2w)) → 2`, uniformly up to the axis. -/
lemma plus_tendsto :
    Tendsto (fun w => plusI w * Complex.exp (-w) / root w) rightHalf (𝓝 2) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have l : Tendsto (fun w : ℂ => 6 * (√‖w‖)⁻¹) rightHalf (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp
      norm_tendsto_rightHalf).const_mul 6
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ l
  filter_upwards [ev_rightHalf] with w ⟨hw, hr⟩
  have nw := norm_pos_iff.mpr hw
  have r0 := root_ne hw
  have ex : Complex.exp w * Complex.exp (-w) = 1 := by rw [← Complex.exp_add]; simp
  have e : plusI w * Complex.exp (-w) / root w - 2 =
      (plusI w - 2 * (Complex.exp w * root w)) * Complex.exp (-w) * (1 / root w) := by
    field_simp
    linear_combination (2 * root w) * ex
  rw [e, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, norm_div, norm_one]
  have ex' : Real.exp w.re * Real.exp (-w.re) = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ 6 * Real.exp w.re / ‖w‖ * Real.exp (-w.re) * √‖w‖ := by
        gcongr
        · exact plus_bound hw hr
        · exact inv_norm_root_le hw
    _ = 6 * (Real.exp w.re * Real.exp (-w.re)) * (√‖w‖ / ‖w‖) := by ring
    _ = _ := by rw [ex', mul_one, Real.sqrt_div_self]

lemma minus_bound {w : ℂ} (hw : w ≠ 0) (hr : 0 ≤ w.re) :
    ‖minusI w‖ ≤ 170 * (Real.exp w.re * ‖w‖ ^ (-(2 / 3) : ℝ) + 1 / √‖w‖) := by
  have h := vanishing_bound (h := fun t => 1 - (Real.cos t : ℂ)) (h' := fun t => (Real.sin t : ℂ))
    (fun t => by simpa using ((Real.hasDerivAt_cos t).ofReal_comp.const_sub 1)) (by fun_prop)
    (by simp) (B := 4) ?_ hw hr
  · rw [show (5 * 4 + 150 : ℝ) = 170 by norm_num] at h
    exact h
  · have := intervalIntegral.integral_mono_on (a := 0) (b := Real.pi) (μ := volume) Real.pi_pos.le
      ((by fun_prop : Continuous fun t : ℝ => ‖(Real.sin t : ℂ)‖ ^ 2).intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) fun t _ => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact Real.sin_sq_le_one t
    refine this.trans ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    exact Real.pi_lt_four.le

lemma rpow_sixth {x : ℝ} (hx : 0 < x) : x ^ (-(2 / 3) : ℝ) * √x = x ^ (-(1 / 6) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
  norm_num

lemma minus_tendsto_large {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atTop) :
    Tendsto (fun i => minusI (w i) * Complex.exp (-w i) / root (w i)) l (𝓝 0) := by
  have hn : Tendsto (fun i => ‖w i‖) l atTop :=
    tendsto_atTop_mono (fun i => (le_abs_self _).trans (Complex.abs_re_le_norm (w i))) h
  have lim : Tendsto (fun i => 170 * (‖w i‖ ^ (-(1 / 6) : ℝ) + Real.exp (-(w i).re))) l (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h)).const_mul 170
    simpa using this
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [h.eventually_gt_atTop 0] with i hi
  have hw : w i ≠ 0 := fun h => by simp [h] at hi
  have nw := norm_pos_iff.mpr hw
  have sw := Real.sqrt_pos.mpr nw
  rw [div_eq_mul_one_div, norm_mul, norm_mul, Complex.norm_exp, Complex.neg_re, norm_div, norm_one]
  have ex' : Real.exp (w i).re * Real.exp (-(w i).re) = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ 170 * (Real.exp (w i).re * ‖w i‖ ^ (-(2 / 3) : ℝ) + 1 / √‖w i‖) *
        Real.exp (-(w i).re) * √‖w i‖ := by
        gcongr
        · exact minus_bound hw hi.le
        · exact inv_norm_root_le hw
    _ = 170 * ((Real.exp (w i).re * Real.exp (-(w i).re)) * (‖w i‖ ^ (-(2 / 3) : ℝ) * √‖w i‖) +
        Real.exp (-(w i).re) * (1 / √‖w i‖ * √‖w i‖)) := by ring
    _ = _ := by rw [ex', one_mul, rpow_sixth nw, one_div_mul_cancel sw.ne', mul_one]

lemma minus_strip_le {S : ℝ} {w : ℂ} (h0 : 0 ≤ w.re) (hS : w.re ≤ S) (hc : 1 ≤ w.im) :
    ‖minusI w * Complex.exp (-w) / root w - 2 * second w‖ ≤
      (4 * Real.exp (2 * S) * S + 6 + 4 * S) * √(1 + S) * (√w.im)⁻¹ := by
  have c0 : 0 < w.im := by linarith
  have S0 : 0 ≤ S := h0.trans hS
  have hw : w ≠ 0 := fun h => by simp [h] at c0
  have r0 := root_ne hw
  have ex : Complex.exp w * Complex.exp (-(2 * w)) = Complex.exp (-w) := by
    rw [← Complex.exp_add]
    ring_nf
  have e : minusI w * Complex.exp (-w) / root w - 2 * second w =
      (phi w - 2 * (Complex.I * root w)) * Complex.exp (-(2 * w)) * (1 / root w) := by
    rw [phi_eq, second, ← ex]
    field_simp
  have nw : ‖w‖ ≤ (1 + S) * w.im := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_nonneg h0, abs_of_pos c0] at this
    nlinarith
  have n2 : √‖w‖ ≤ √(1 + S) * √w.im := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt nw
  rw [e, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_exp]
  have e1 : Real.exp (-(2 * w)).re ≤ 1 := by
    rw [Real.exp_le_one_iff]
    simpa using h0
  calc _ ≤ (4 * Real.exp (2 * S) * S + 6 + 4 * S) / w.im * 1 * (√(1 + S) * √w.im) := by
        gcongr
        · exact minus_strip h0 hS hc
        · exact (inv_norm_root_le hw).trans n2
    _ = (4 * Real.exp (2 * S) * S + 6 + 4 * S) * √(1 + S) * (√w.im / w.im) := by ring
    _ = _ := by rw [Real.sqrt_div_self]

/-- `e^{-w} π(I_0 - I_1)/√(π/(2w)) - 2i e^{-2w} → 0` in the closed first quadrant. -/
lemma minus_tendsto :
    Tendsto (fun w => minusI w * Complex.exp (-w) / root w - 2 * second w) quadrant (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  have hq : ∀ᶠ w in (u : Filter ℂ), 0 ≤ w.re ∧ 0 ≤ w.im := hu (mem_inf_of_right (mem_principal_self _))
  by_cases h : Tendsto (fun w : ℂ => w.re) u atTop
  · have h1 := minus_tendsto_large (w := fun w => w) h
    have h2 : Tendsto (fun w => 2 * second w) (u : Filter ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have : Tendsto (fun w : ℂ => 2 * Real.exp (-(2 * w.re))) (u : Filter ℂ) (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (h.const_mul_atTop (two_pos (α := ℝ)))).const_mul 2
      refine this.congr fun w => ?_
      rw [norm_mul, norm_second, Complex.norm_ofNat]
    simpa using h1.sub h2
  · rw [tendsto_atTop] at h
    push Not at h
    obtain ⟨S, hS⟩ := h
    have hS' : ∀ᶠ w : ℂ in (u : Filter ℂ), w.re ≤ S := by
      exact hS.mono fun w h => h.le
    have hn : Tendsto (fun w : ℂ => ‖w‖) (u : Filter ℂ) atTop :=
      tendsto_norm_cobounded_atTop.mono_left (hu.trans inf_le_left)
    have him : Tendsto (fun w : ℂ => w.im) (u : Filter ℂ) atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-S) hn)
      filter_upwards [hq, hS'] with w h1 h2
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_nonneg h1.1, abs_of_nonneg h1.2] at this
      linarith
    have lim := ((tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).comp him).const_mul
      ((4 * Real.exp (2 * S) * S + 6 + 4 * S) * √(1 + S))
    rw [mul_zero] at lim
    refine squeeze_zero_norm' ?_ lim
    filter_upwards [hq, hS', him.eventually_ge_atTop 1] with w h1 h2 h3
    exact minus_strip_le h1.1 h2 h3

lemma scaled_zero (w : ℂ) : scaled 0 w = (plusI w * Complex.exp (-w) / root w +
    minusI w * Complex.exp (-w) / root w) / 2 := by
  rw [scaled, plusI_eq, minusI_eq]
  ring

lemma scaled_one (w : ℂ) : scaled 1 w = (plusI w * Complex.exp (-w) / root w -
    minusI w * Complex.exp (-w) / root w) / 2 := by
  rw [scaled, plusI_eq, minusI_eq]
  ring

lemma scaled_step (d : ℤ) {w : ℂ} (hw : w ≠ 0) :
    scaled (d + 1) w = scaled (d - 1) w - 2 * d * w⁻¹ * scaled d w := by
  have h := besselIC_recurrence d w
  have : besselIC (d + 1) w = besselIC (d - 1) w - 2 * d * w⁻¹ * besselIC d w := by
    field_simp
    linear_combination -h
  rw [scaled, scaled, scaled, this]
  ring

lemma norm_second_le {w : ℂ} (hr : 0 ≤ w.re) : ‖second w‖ ≤ 1 := by
  rw [norm_second, Real.exp_le_one_iff]
  linarith

lemma inv_tendsto_quadrant : Tendsto (fun w : ℂ => w⁻¹) quadrant (𝓝 0) :=
  tendsto_inv₀_cobounded.mono_left inf_le_left

lemma ev_quadrant : ∀ᶠ w in quadrant, w ≠ 0 ∧ 0 ≤ w.re := quadrant_le ev_rightHalf

/-- Leading behaviour of every fixed order, uniform in the closed first quadrant:
`π I_k(w) e^{-w}/√(π/(2w)) - (1 + (-1)^k i e^{-2w}) → 0` as `|w| → ∞`. -/
theorem scaled_tendsto (k : ℕ) :
    Tendsto (fun w => scaled k w - (1 + (-1) ^ k * second w)) quadrant (𝓝 0) := by
  have h0 : Tendsto (fun w => scaled 0 w - (1 + second w)) quadrant (𝓝 0) := by
    have := ((plus_tendsto.mono_left quadrant_le).sub_const 2 |>.add minus_tendsto).div_const 2
    rw [sub_self, zero_add, zero_div] at this
    refine this.congr fun w => ?_
    rw [scaled_zero]
    ring
  have h1 : Tendsto (fun w => scaled 1 w - (1 - second w)) quadrant (𝓝 0) := by
    have := ((plus_tendsto.mono_left quadrant_le).sub_const 2 |>.sub minus_tendsto).div_const 2
    rw [sub_self, sub_zero, zero_div] at this
    refine this.congr fun w => ?_
    rw [scaled_one]
    ring
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa [sub_eq_add_neg] using h1
  | more k ih ih1 =>
    have small : Tendsto (fun w => 2 * ((k : ℂ) + 1) * w⁻¹ * scaled ((k + 1 : ℕ) : ℤ) w)
        quadrant (𝓝 0) := by
      have b : ∀ᶠ w in quadrant, ‖scaled ((k + 1 : ℕ) : ℤ) w‖ ≤ 3 := by
        filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp ih1).eventually_le_const one_pos,
          ev_quadrant] with w h1 h2
        have h3 : ‖1 + (-1 : ℂ) ^ (k + 1) * second w‖ ≤ 2 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          linarith [norm_second_le h2.2]
        calc _ = ‖(scaled ((k + 1 : ℕ) : ℤ) w - (1 + (-1) ^ (k + 1) * second w)) +
              (1 + (-1) ^ (k + 1) * second w)‖ := by rw [sub_add_cancel]
          _ ≤ 1 + 2 := (norm_add_le _ _).trans (add_le_add h1 h3)
          _ = 3 := by norm_num
      have z : Tendsto (fun w : ℂ => 2 * ((k : ℂ) + 1) * w⁻¹) quadrant (𝓝 0) := by
        simpa using inv_tendsto_quadrant.const_mul (2 * ((k : ℂ) + 1))
      exact z.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le b)
    have := ih.sub small
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [ev_quadrant] with w hw
    have e := scaled_step ((k + 1 : ℕ) : ℤ) hw.1
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring] at e
    rw [e, pow_succ, pow_succ]
    push_cast
    ring

end Asymptotics

/-! ### Ratios along paths with a volume-dependent tilt -/

section Ratios

/-- `x sin ε + i x cos ε`, that is `i x e^{-iε}`. -/
def tilted (x ε : ℝ) : ℂ := Complex.I * x * Complex.exp (-(Complex.I * ε))

lemma tilted_eq (x ε : ℝ) :
    tilted x ε = ((x * Real.sin ε : ℝ) : ℂ) + ((x * Real.cos ε : ℝ) : ℂ) * Complex.I := by
  rw [tilted, show -(Complex.I * ε) = ((-ε : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  linear_combination (-(x * Complex.sin ε)) * Complex.I_sq

lemma tilted_re (x ε : ℝ) : (tilted x ε).re = x * Real.sin ε := by
  rw [tilted_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]

lemma tilted_im (x ε : ℝ) : (tilted x ε).im = x * Real.cos ε := by
  rw [tilted_eq]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
    Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add]

lemma norm_tilted {x : ℝ} (hx : 0 ≤ x) (ε : ℝ) : ‖tilted x ε‖ = x := by
  rw [tilted, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hx, Complex.norm_exp]
  simp

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

lemma tilted_quadrant {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (tilted x (ε x)).re ∧ 0 ≤ (tilted x (ε x)).im := by
  have := Real.pi_pos
  rw [tilted_re, tilted_im]
  exact ⟨mul_nonneg hx (Real.sin_nonneg_of_nonneg_of_le_pi (h0 x) (by linarith [h1 x])),
    mul_nonneg hx (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h0 x], h1 x⟩)⟩

lemma tilted_tendsto : Tendsto (fun x => tilted x (ε x)) atTop quadrant := by
  refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp ?_, tendsto_principal.mpr ?_⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact (norm_tilted hx _).symm
  · filter_upwards [eventually_ge_atTop 0] with x hx
    exact tilted_quadrant h0 h1 hx

/-- The phase of the second exponential is that of the axis, up to `2/x`. -/
lemma second_phase {x : ℝ} (hx : 0 < x) : ‖second (tilted x (ε x)) -
    Real.exp (-(2 * (x * Real.sin (ε x)))) * (Complex.I * Complex.exp (-(2 * x) * Complex.I))‖ ≤
      2 / x := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin (ε x) := Real.sin_nonneg_of_nonneg_of_le_pi (h0 x) (by linarith [h1 x])
  have hc : 0 ≤ Real.cos (ε x) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [h0 x], h1 x⟩
  obtain ⟨s, hs'⟩ : ∃ s, s = Real.sin (ε x) := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c, c = Real.cos (ε x) := ⟨_, rfl⟩
  have sc : s ^ 2 + c ^ 2 = 1 := by rw [hs', hc']; exact Real.sin_sq_add_cos_sq _
  have hd : x * (1 - c) ≤ (x * s) ^ 2 / x := by
    rw [le_div_iff₀ hx]
    have : 1 - c ≤ s ^ 2 := by nlinarith
    nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left this (sq_nonneg x)]
  have hd0 : 0 ≤ x * (1 - c) := mul_nonneg hx.le (by nlinarith [sq_nonneg s])
  have e : second (tilted x (ε x)) -
      Real.exp (-(2 * (x * Real.sin (ε x)))) * (Complex.I * Complex.exp (-(2 * x) * Complex.I)) =
      Real.exp (-(2 * (x * s))) * (Complex.I * Complex.exp (((-(2 * x) : ℝ) : ℂ) * Complex.I)) *
        (Complex.exp (Complex.I * ((2 * (x * (1 - c)) : ℝ) : ℂ)) - 1) := by
    have a : -(2 * (((x * s : ℝ) : ℂ) + ((x * c : ℝ) : ℂ) * Complex.I)) =
        ((-(2 * (x * s)) : ℝ) : ℂ) + ((-(2 * x) : ℝ) : ℂ) * Complex.I +
          Complex.I * ((2 * (x * (1 - c)) : ℝ) : ℂ) := by
      push_cast
      ring
    have b : (-(2 * x) * Complex.I : ℂ) = ((-(2 * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [second, tilted_eq, ← hs', ← hc', a, b, Complex.exp_add, Complex.exp_add, Complex.ofReal_exp]
    ring
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have b1 : ‖Complex.exp (Complex.I * ((2 * (x * (1 - c)) : ℝ) : ℂ)) - 1‖ ≤ 2 * (x * (1 - c)) := by
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have b2 : Real.exp (-(2 * (x * s))) * (x * s) ^ 2 ≤ 1 := by
    have h : x * s ≤ Real.exp (x * s) := by linarith [Real.add_one_le_exp (x * s)]
    have xs : 0 ≤ x * s := mul_nonneg hx.le (hs'.symm ▸ hs)
    have h2 : (x * s) ^ 2 ≤ Real.exp (2 * (x * s)) := by
      rw [two_mul, Real.exp_add, ← sq]
      gcongr
    rw [Real.exp_neg, inv_mul_le_one₀ (Real.exp_pos _)]
    exact h2
  calc _ ≤ Real.exp (-(2 * (x * s))) * (2 * ((x * s) ^ 2 / x)) := by gcongr; exact b1.trans (by gcongr)
    _ = 2 * (Real.exp (-(2 * (x * s))) * (x * s) ^ 2) / x := by ring
    _ ≤ 2 * 1 / x := by gcongr
    _ = _ := by rw [mul_one]

omit h0 h1 in
lemma exp_kpi (k : ℕ) : Complex.exp (-(2 * ((k * Real.pi : ℝ) : ℂ)) * Complex.I) = 1 := by
  rw [show -(2 * ((k * Real.pi : ℝ) : ℂ)) * Complex.I = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast
    ring]
  exact Complex.exp_int_mul_two_pi_mul_I _

omit h0 h1 in
lemma exp_kpi_half (k : ℕ) :
    Complex.exp (-(2 * ((k * Real.pi + Real.pi / 2 : ℝ) : ℂ)) * Complex.I) = -1 := by
  rw [show -(2 * ((k * Real.pi + Real.pi / 2 : ℝ) : ℂ)) * Complex.I =
      -(2 * ((k * Real.pi : ℝ) : ℂ)) * Complex.I + -(Real.pi * Complex.I) by
    push_cast
    ring, Complex.exp_add, exp_kpi, one_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

omit h0 h1 in
lemma seq_tendsto (a : ℝ) : Tendsto (fun k : ℕ => (k : ℝ) * Real.pi + a) atTop atTop :=
  tendsto_atTop_add_const_right _ a (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos)

/-- `scaled` along the path. -/
lemma path_scaled (k : ℕ) : Tendsto (fun x => scaled k (tilted x (ε x)) -
    (1 + (-1) ^ k * second (tilted x (ε x)))) atTop (𝓝 0) :=
  (scaled_tendsto k).comp (tilted_tendsto h0 h1)

omit h0 h1 in
lemma besselIC_natAbs (d : ℤ) (w : ℂ) : besselIC d w = besselIC (d.natAbs : ℤ) w := by
  rcases Int.natAbs_eq d with h | h
  · rw [← h]
  · nth_rw 1 [h]
    exact besselIC_neg_order _ _

omit h0 h1 in
lemma ratio_scaled {w : ℂ} (hw : w ≠ 0) (n m : ℤ) :
    besselIC n w / besselIC m w = scaled n w / scaled m w := by
  have r0 := root_ne hw
  rw [scaled, scaled, div_div_div_cancel_right₀ r0, mul_div_mul_right _ _ (Complex.exp_ne_zero _),
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]

/-- At `x = kπ` and `x = kπ + π/2` the leading term is `1 ± iρ` with `ρ = e^{-2 x sin ε(x)}`, so the
denominator stays away from zero. If the ratio converges to `L`, both signs give a relation. -/
lemma sampled {n m : ℕ} {L : ℂ} (hL : Tendsto (fun x => besselIC n (tilted x (ε x)) /
    besselIC m (tilted x (ε x))) atTop (𝓝 L)) {a : ℝ} {τ : ℂ} (hτ : τ = 1 ∨ τ = -1)
    (ha : ∀ k : ℕ, Complex.exp (-(2 * ((k * Real.pi + a : ℝ) : ℂ)) * Complex.I) = τ) :
    Tendsto (fun k : ℕ => (1 - L) + ((-1) ^ n - L * (-1) ^ m) * (Complex.I * τ) *
      Real.exp (-(2 * ((k * Real.pi + a) * Real.sin (ε (k * Real.pi + a)))))) atTop (𝓝 0) := by
  have sq := seq_tendsto a
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun k : ℕ => (k : ℝ) * Real.pi + a := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun k => Real.exp (-(2 * (X k * Real.sin (ε (X k))))) := ⟨_, rfl⟩
  rw [← hX] at sq
  have hτ1 : ‖τ‖ = 1 := by rcases hτ with h | h <;> simp [h]
  have sec : Tendsto (fun k => second (tilted (X k) (ε (X k))) - ρ k * (Complex.I * τ)) atTop (𝓝 0) := by
    have l : Tendsto (fun k => 2 / X k) atTop (𝓝 0) := sq.const_div_atTop 2
    refine squeeze_zero_norm' ?_ l
    filter_upwards [sq.eventually_gt_atTop 0] with k hk
    have := second_phase h0 h1 hk
    have e := ha k
    rw [show (k * Real.pi + a : ℝ) = X k by rw [hX]] at e
    have r : ρ k = Real.exp (-(2 * (X k * Real.sin (ε (X k))))) := by rw [hρ]
    rwa [e, ← r] at this
  have sc (j : ℕ) : Tendsto (fun k => scaled j (tilted (X k) (ε (X k))) -
      (1 + (-1) ^ j * (ρ k * (Complex.I * τ)))) atTop (𝓝 0) := by
    have := ((path_scaled h0 h1 j).comp sq).add (sec.const_mul ((-1) ^ j))
    rw [mul_zero, add_zero] at this
    refine this.congr fun k => ?_
    simp only [Function.comp]
    ring
  have ne : ∀ᶠ k in atTop, scaled m (tilted (X k) (ε (X k))) ≠ 0 := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (sc m)).eventually_lt_const one_pos]
      with k hk h
    rw [h, zero_sub, norm_neg] at hk
    have hre : (1 + (-1 : ℂ) ^ m * (ρ k * (Complex.I * τ))).re = 1 := by
      rcases hτ with h | h <;> rcases neg_one_pow_eq_or ℂ m with h' | h' <;> simp [h, h']
    have := Complex.abs_re_le_norm (1 + (-1 : ℂ) ^ m * (ρ k * (Complex.I * τ)))
    rw [hre, abs_one] at this
    linarith
  have bd : ∀ᶠ k in atTop, ‖scaled m (tilted (X k) (ε (X k)))‖ ≤ 3 := by
    filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (sc m)).eventually_le_const one_pos,
      sq.eventually_ge_atTop 0] with k hk hx
    have hs := (tilted_quadrant h0 h1 hx).1
    rw [tilted_re] at hs
    have r1 : ρ k ≤ 1 := by rw [hρ]; exact Real.exp_le_one_iff.mpr (by linarith)
    have r0 : 0 ≤ ρ k := by rw [hρ]; exact (Real.exp_pos _).le
    have : ‖1 + (-1 : ℂ) ^ m * (ρ k * (Complex.I * τ))‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul, norm_mul,
        Complex.norm_I, hτ1, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg r0]
      linarith
    calc _ = ‖(scaled m (tilted (X k) (ε (X k))) - (1 + (-1) ^ m * (ρ k * (Complex.I * τ)))) +
          (1 + (-1) ^ m * (ρ k * (Complex.I * τ)))‖ := by rw [sub_add_cancel]
      _ ≤ 1 + 2 := (norm_add_le _ _).trans (add_le_add hk this)
      _ = 3 := by norm_num
  have rel : Tendsto (fun k => scaled n (tilted (X k) (ε (X k))) -
      L * scaled m (tilted (X k) (ε (X k)))) atTop (𝓝 0) := by
    have z := ((hL.comp sq).sub_const L)
    rw [sub_self] at z
    refine (z.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le bd)).congr' ?_
    filter_upwards [ne, sq.eventually_gt_atTop 0] with k hk hx
    have w0 : tilted (X k) (ε (X k)) ≠ 0 := norm_pos_iff.mp (by rwa [norm_tilted hx.le])
    simp only [Function.comp]
    rw [ratio_scaled w0, sub_mul, div_mul_cancel₀ _ hk]
  have fin := (rel.sub (sc n)).add ((sc m).const_mul L)
  rw [mul_zero, sub_zero, add_zero] at fin
  refine fin.congr fun k => ?_
  rw [hρ, hX]
  ring

omit h1 in
lemma sin_scale {x : ℝ} (hx : 0 ≤ x) : x * Real.sin (ε x) ≤ x * ε x := by
  gcongr
  exact Real.sin_le (h0 x)

/-- `x ε(x) → ∞` and `x sin ε(x) → ∞` are the same condition. -/
lemma tilt_iff : Tendsto (fun x => x * ε x) atTop atTop ↔
    Tendsto (fun x => x * Real.sin (ε x)) atTop atTop := by
  constructor
  · intro h
    refine tendsto_atTop_mono' _ ?_ (h.const_mul_atTop (by positivity : 0 < 2 / Real.pi))
    filter_upwards [eventually_ge_atTop 0] with x hx
    calc 2 / Real.pi * (x * ε x) = x * (2 / Real.pi * ε x) := by ring
      _ ≤ _ := by gcongr; exact Real.mul_le_sin (h0 x) (h1 x)
  · intro h
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_ge_atTop 0] with x hx using sin_scale h0 hx

omit h0 h1 in
/-- If `Re w → +∞` along any filter, then `scaled k w → 1` for every fixed `k : ℕ`. `ratio_large` deduces
that `I_d(w) ≠ 0` eventually for every fixed integer `d`. -/
theorem scaled_large {ι : Type*} {l : Filter ι} {w : ι → ℂ} (h : Tendsto (fun i => (w i).re) l atTop)
    (k : ℕ) : Tendsto (fun i => scaled k (w i)) l (𝓝 1) := by
  have hn : Tendsto (fun i => ‖w i‖) l atTop :=
    tendsto_atTop_mono (fun i => (le_abs_self _).trans (Complex.abs_re_le_norm (w i))) h
  have hr : Tendsto w l rightHalf := by
    refine tendsto_inf.mpr ⟨tendsto_norm_atTop_iff_cobounded.mp hn, tendsto_principal.mpr ?_⟩
    exact h.eventually_ge_atTop 0
  have p := plus_tendsto.comp hr
  have m := minus_tendsto_large h
  induction k using Nat.twoStepInduction with
  | zero =>
    have := (p.add m).div_const 2
    rw [add_zero, div_self two_ne_zero] at this
    exact this.congr fun i => (scaled_zero _).symm
  | one =>
    have := (p.sub m).div_const 2
    rw [sub_zero, div_self two_ne_zero] at this
    exact this.congr fun i => (scaled_one _).symm
  | more k ih ih1 =>
    have z : Tendsto (fun i => 2 * ((k : ℂ) + 1) * (w i)⁻¹ * scaled ((k + 1 : ℕ) : ℤ) (w i)) l (𝓝 0) := by
      have := ((tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hn)).const_mul
        (2 * ((k : ℂ) + 1))).mul ih1
      simpa using this
    have := ih.sub z
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    have e := scaled_step ((k + 1 : ℕ) : ℤ) (norm_pos_iff.mp hi)
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring] at e
    rw [e]
    push_cast
    ring

omit h0 h1 in
/-- `Re w → +∞` along any filter suffices for `I_n(w)/I_m(w) → 1` with fixed integers `n, m`, and then
`I_m(w) ≠ 0` eventually. No condition on `Im w` is used. -/
theorem ratio_large {ι : Type*} {l : Filter ι} {w : ι → ℂ} (h : Tendsto (fun i => (w i).re) l atTop)
    (n m : ℤ) : (∀ᶠ i in l, besselIC m (w i) ≠ 0) ∧
      Tendsto (fun i => besselIC n (w i) / besselIC m (w i)) l (𝓝 1) := by
  have hn := scaled_large h n.natAbs
  have hm := scaled_large h m.natAbs
  constructor
  · filter_upwards [hm.eventually_ne one_ne_zero] with i hi h2
    rw [besselIC_natAbs] at h2
    exact hi (by rw [scaled, h2]; simp)
  · have := hn.div hm one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [h.eventually_gt_atTop 0] with i hi
    have w0 : w i ≠ 0 := fun h => by simp [h] at hi
    rw [besselIC_natAbs n, besselIC_natAbs m, ratio_scaled w0]
    rfl

/-- A finite limit of `I_n/I_m` along the path can only be `1`, for every parity of `n - m`. Here
`x/0 = 0` at zeros of the denominator. -/
theorem ratio_limit_one {n m : ℤ} {L : ℂ} (hL : Tendsto (fun x => besselIC n (tilted x (ε x)) /
    besselIC m (tilted x (ε x))) atTop (𝓝 L)) : L = 1 := by
  simp only [besselIC_natAbs n, besselIC_natAbs m] at hL
  obtain ⟨n, hn⟩ : ∃ k, k = n.natAbs := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ k, k = m.natAbs := ⟨_, rfl⟩
  rw [← hn, ← hm] at hL
  have s1 := sampled h0 h1 hL (a := 0) (Or.inl rfl) fun k => by rw [add_zero]; exact exp_kpi k
  have s2 := sampled h0 h1 hL (a := Real.pi / 2) (Or.inr rfl) exp_kpi_half
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = (-1) ^ n - L * (-1) ^ m := ⟨_, rfl⟩
  rw [← hb] at s1 s2
  -- `b ρ → 0`, since the two samples carry opposite signs and `ρ ≥ 0`
  by_cases b0 : b = 0
  · simp only [b0, zero_mul, add_zero] at s1
    exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds s1)).symm
  have d := (s1.sub s2).norm
  rw [sub_zero, norm_zero] at d
  have z : Tendsto (fun k : ℕ => ‖b‖ *
      Real.exp (-(2 * ((k * Real.pi + 0) * Real.sin (ε (k * Real.pi + 0)))))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) d
    have e (u v : ℝ) : (1 - L) + b * (Complex.I * 1) * u - ((1 - L) + b * (Complex.I * -1) * v) =
        b * Complex.I * ((u + v : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    gcongr
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have z' : Tendsto (fun k : ℕ => b * (Complex.I * 1) *
      Real.exp (-(2 * ((k * Real.pi + 0) * Real.sin (ε (k * Real.pi + 0)))))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine z.congr fun k => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, norm_one, mul_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have := s1.sub z'
  simp only [add_sub_cancel_right, sub_zero] at this
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds this)).symm

omit h0 h1 in
lemma parity_pow {n m : ℤ} (h : Odd (n - m)) :
    ((-1 : ℂ) ^ n.natAbs = 1 ∧ (-1 : ℂ) ^ m.natAbs = -1) ∨
      ((-1 : ℂ) ^ n.natAbs = -1 ∧ (-1 : ℂ) ^ m.natAbs = 1) := by
  rcases Int.even_or_odd n with hn | hn
  · left
    have hm : Odd m := by
      by_contra h2
      exact (Int.not_even_iff_odd.mpr h) (hn.sub (Int.not_odd_iff_even.mp h2))
    exact ⟨(Int.natAbs_even.mpr hn).neg_one_pow, (Int.natAbs_odd.mpr hm).neg_one_pow⟩
  · right
    have hm : Even m := by
      by_contra h2
      exact (Int.not_even_iff_odd.mpr h) (hn.sub_odd (Int.not_even_iff_odd.mp h2))
    exact ⟨(Int.natAbs_odd.mpr hn).neg_one_pow, (Int.natAbs_even.mpr hm).neg_one_pow⟩

/-- `scaled` is eventually bounded by `3` along the path. -/
lemma path_bounded (k : ℕ) : ∀ᶠ x in atTop, ‖scaled k (tilted x (ε x))‖ ≤ 3 := by
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (path_scaled h0 h1 k)).eventually_le_const
    one_pos, eventually_ge_atTop 0] with x hk hx
  have := norm_second_le (tilted_quadrant h0 h1 hx).1
  have h2 : ‖1 + (-1 : ℂ) ^ k * second (tilted x (ε x))‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith
  calc _ = ‖(scaled k (tilted x (ε x)) - (1 + (-1) ^ k * second (tilted x (ε x)))) +
        (1 + (-1) ^ k * second (tilted x (ε x)))‖ := by rw [sub_add_cancel]
    _ ≤ 1 + 2 := (norm_add_le _ _).trans (add_le_add hk h2)
    _ = 3 := by norm_num

/-- Orders of opposite parity. For an arbitrary tilt function with values in `[0, π/2]` the ratio
`I_n/I_m` has a finite limit exactly when `x ε(x) → ∞`. Here `x/0 = 0` at zeros of the denominator. -/
theorem odd_ratio_iff {n m : ℤ} (hnm : Odd (n - m)) :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      atTop (𝓝 L)) ↔ Tendsto (fun x => x * ε x) atTop atTop := by
  rw [tilt_iff h0 h1]
  constructor
  · rintro ⟨L, hL⟩
    have L1 := ratio_limit_one h0 h1 hL
    subst L1
    have ne : ∀ᶠ x in atTop, besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)) ≠ 0 :=
      hL.eventually_ne one_ne_zero
    have z := hL.sub_const 1
    rw [sub_self] at z
    have rel : Tendsto (fun x => scaled n.natAbs (tilted x (ε x)) -
        scaled m.natAbs (tilted x (ε x))) atTop (𝓝 0) := by
      refine (z.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
        (path_bounded h0 h1 m.natAbs))).congr' ?_
      filter_upwards [ne, eventually_gt_atTop 0] with x hx x0
      have w0 : tilted x (ε x) ≠ 0 := norm_pos_iff.mp (by rwa [norm_tilted x0.le])
      rw [besselIC_natAbs n, besselIC_natAbs m, ratio_scaled w0] at hx ⊢
      rw [sub_mul, div_mul_cancel₀ _ (div_ne_zero_iff.mp hx).2, one_mul]
    have q := (rel.sub (path_scaled h0 h1 n.natAbs)).add (path_scaled h0 h1 m.natAbs)
    rw [sub_zero, add_zero] at q
    have q2 : Tendsto (fun x => 2 * Real.exp (-(2 * (x * Real.sin (ε x))))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at q
      refine q.congr fun x => ?_
      rw [← tilted_re, ← norm_second]
      rcases parity_pow hnm with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · rw [show ∀ a b c : ℂ, a - b - (a - (1 + 1 * c)) + (b - (1 + -1 * c)) = 2 * c by intros; ring,
          norm_mul, Complex.norm_ofNat]
      · rw [show ∀ a b c : ℂ, a - b - (a - (1 + -1 * c)) + (b - (1 + 1 * c)) = -(2 * c) by
          intros; ring, norm_neg, norm_mul, Complex.norm_ofNat]
    rw [tendsto_atTop]
    intro b
    have ev := q2.eventually_lt_const (by positivity : 0 < 2 * Real.exp (-(2 * b)))
    filter_upwards [ev] with x hx
    have := Real.exp_lt_exp.mp (lt_of_mul_lt_mul_left hx two_pos.le)
    linarith
  · intro h
    exact ⟨1, (ratio_large (w := fun x => tilted x (ε x)) (by simpa only [tilted_re] using h) n m).2⟩

end Ratios

/-! ### Orders of equal parity -/

section EqualParity

lemma quadrant_bounded (k : ℕ) : ∀ᶠ w in quadrant, ‖scaled k w‖ ≤ 3 := by
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (scaled_tendsto k)).eventually_le_const
    one_pos, ev_quadrant] with w hk hw
  have := norm_second_le hw.2
  have h2 : ‖1 + (-1 : ℂ) ^ k * second w‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    linarith
  calc _ = ‖(scaled k w - (1 + (-1) ^ k * second w)) + (1 + (-1) ^ k * second w)‖ := by
        rw [sub_add_cancel]
    _ ≤ 1 + 2 := (norm_add_le _ _).trans (add_le_add hk h2)
    _ = 3 := by norm_num

lemma diff_step (m j : ℕ) : Tendsto (fun w => w * (scaled ((m + 2 * j : ℕ) : ℤ) w - scaled m w) +
    2 * j * (m + j) * (1 - (-1) ^ m * second w)) quadrant (𝓝 0) := by
  induction j with
  | zero => simpa using tendsto_const_nhds
  | succ j ih =>
    have h := (ih.sub ((scaled_tendsto (m + 2 * j + 1)).const_mul (2 * ((m : ℂ) + 2 * j + 1))))
    rw [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [ev_quadrant] with w hw
    have e := scaled_step ((m + 2 * j + 1 : ℕ) : ℤ) hw.1
    rw [show ((m + 2 * j + 1 : ℕ) : ℤ) + 1 = ((m + 2 * (j + 1) : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 * j + 1 : ℕ) : ℤ) - 1 = ((m + 2 * j : ℕ) : ℤ) by push_cast; ring] at e
    have p : (-1 : ℂ) ^ (m + 2 * j + 1) = -(-1) ^ m := by
      rw [pow_succ, pow_add, pow_mul]
      simp
    rw [e, p]
    have := hw.1
    push_cast
    field_simp
    ring

/-- For equal parity the leading terms cancel, and the next order is fixed by the recurrence. -/
lemma diff_tendsto {n m : ℕ} (h : Even ((n : ℤ) - m)) :
    Tendsto (fun w => w * (scaled n w - scaled m w) -
      ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) / 2 * (1 - (-1) ^ m * second w)) quadrant (𝓝 0) := by
  have main (n m : ℕ) (hmn : m ≤ n) (h : Even ((n : ℤ) - m)) :
      (-1 : ℂ) ^ n = (-1) ^ m ∧ Tendsto (fun w => w * (scaled n w - scaled m w) -
        ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) / 2 * (1 - (-1) ^ m * second w)) quadrant (𝓝 0) := by
    obtain ⟨r, hr⟩ := h
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = m + 2 * j := ⟨r.toNat, by omega⟩
    refine ⟨by rw [pow_add, pow_mul]; simp, (diff_step m j).congr fun w => ?_⟩
    push_cast
    ring
  rcases le_total m n with hmn | hmn
  · exact (main n m hmn h).2
  · obtain ⟨p, t⟩ := main m n hmn (by rw [← neg_sub]; exact h.neg)
    have := t.neg
    rw [neg_zero] at this
    refine this.congr fun w => ?_
    rw [← p]
    ring

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

omit h0 h1 in
lemma scaled_iff (m : ℤ) : Tendsto (fun x => x * ‖scaled m.natAbs (tilted x (ε x))‖) atTop atTop ↔
    Tendsto (fun x => x * √x * Real.exp (-(x * Real.sin (ε x))) * ‖besselIC m (tilted x (ε x))‖)
      atTop atTop := by
  have c0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [← tendsto_const_mul_atTop_of_pos (l := atTop) (f := fun x => x * √x *
    Real.exp (-(x * Real.sin (ε x))) * ‖besselIC m (tilted x (ε x))‖) c0]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [norm_scaled, norm_tilted hx, tilted_re, ← besselIC_natAbs]
  ring

/-- Orders of equal parity with `|n| ≠ |m|`. For an arbitrary tilt function with values in `[0, π/2]`
the ratio `I_n/I_m` has a finite limit exactly when `x^{3/2} e^{-x sin ε(x)} |I_m| → ∞` along the path.
Here `x/0 = 0` at zeros of the denominator. -/
theorem even_ratio_iff {n m : ℤ} (hnm : Even (n - m)) (hne : n.natAbs ≠ m.natAbs) :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      atTop (𝓝 L)) ↔
    Tendsto (fun x => x * √x * Real.exp (-(x * Real.sin (ε x))) * ‖besselIC m (tilted x (ε x))‖)
      atTop atTop := by
  rw [← scaled_iff]
  have path := tilted_tendsto h0 h1
  have ev : Even ((n.natAbs : ℤ) - m.natAbs) := by
    rw [Int.even_sub] at hnm ⊢
    rwa [Int.even_natCast, Int.even_natCast, Int.natAbs_even, Int.natAbs_even]
  have d := (diff_tendsto ev).comp path
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = ((m.natAbs : ℂ) ^ 2 - (n.natAbs : ℂ) ^ 2) / 2 := ⟨_, rfl⟩
  have K0 : K ≠ 0 := by
    rw [hK]
    refine div_ne_zero (sub_ne_zero.mpr fun h => hne ?_) two_ne_zero
    have h' : m.natAbs ^ 2 = n.natAbs ^ 2 := by exact_mod_cast h
    exact (Nat.pow_left_injective two_ne_zero h').symm
  rw [← hK] at d
  constructor
  · rintro ⟨L, hL⟩
    have L1 := ratio_limit_one h0 h1 hL
    subst L1
    by_contra hnot
    rw [tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨M, hM⟩ := hnot
    obtain ⟨l, hl⟩ : ∃ l, l = atTop ⊓ 𝓟 {x : ℝ | x * ‖scaled m.natAbs (tilted x (ε x))‖ < M} :=
      ⟨_, rfl⟩
    have : l.NeBot := by rw [hl]; exact frequently_mem_iff_neBot.mp hM
    have le : l ≤ atTop := by rw [hl]; exact inf_le_left
    have hb : ∀ᶠ x in l, x * ‖scaled m.natAbs (tilted x (ε x))‖ ≤ M := by
      rw [hl]
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with x h
      exact h.le
    have small : Tendsto (fun x => scaled m.natAbs (tilted x (ε x))) l (𝓝 0) := by
      have t : Tendsto (fun x : ℝ => M / x) l (𝓝 0) := (tendsto_id.mono_left le).const_div_atTop M
      refine squeeze_zero_norm' ?_ t
      filter_upwards [hb, le (eventually_gt_atTop 0)] with x h hx
      rwa [le_div_iff₀ hx, mul_comm]
    have s1 := (path_scaled h0 h1 m.natAbs).mono_left le
    have s2 : Tendsto (fun x => 1 - (-1) ^ m.natAbs * second (tilted x (ε x))) l (𝓝 2) := by
      have := (s1.sub small).const_add 2
      rw [sub_zero, add_zero] at this
      refine this.congr fun x => ?_
      ring
    have z := (hL.mono_left le).sub_const 1
    rw [sub_self] at z
    have rel : Tendsto (fun x => tilted x (ε x) * (scaled n.natAbs (tilted x (ε x)) -
        scaled m.natAbs (tilted x (ε x)))) l (𝓝 0) := by
      have b : IsBoundedUnder (· ≤ ·) l (norm ∘ fun x => tilted x (ε x) *
          scaled m.natAbs (tilted x (ε x))) := by
        refine isBoundedUnder_of_eventually_le (a := M) ?_
        filter_upwards [hb, le (eventually_ge_atTop 0)] with x h hx
        simp only [Function.comp, norm_mul, norm_tilted hx]
        exact h
      refine (z.zero_mul_isBoundedUnder_le b).congr' ?_
      filter_upwards [(hL.mono_left le).eventually_ne one_ne_zero, le (eventually_gt_atTop 0)]
        with x hx x0
      have w0 : tilted x (ε x) ≠ 0 := norm_pos_iff.mp (by rwa [norm_tilted x0.le])
      rw [besselIC_natAbs n, besselIC_natAbs m, ratio_scaled w0] at hx ⊢
      have := (div_ne_zero_iff.mp hx).2
      field_simp
    have t := rel.sub ((d.mono_left le).congr fun x => rfl)
    have t2 := s2.const_mul K
    rw [sub_zero] at t
    have := tendsto_nhds_unique (t2.congr fun x => by simp only [Function.comp]; ring) t
    exact mul_ne_zero K0 two_ne_zero this
  · intro h
    refine ⟨1, ?_⟩
    have num : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun x => tilted x (ε x) *
        (scaled n.natAbs (tilted x (ε x)) - scaled m.natAbs (tilted x (ε x)))) := by
      refine isBoundedUnder_of_eventually_le (a := 1 + ‖K‖ * 2) ?_
      filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp d).eventually_le_const one_pos,
        eventually_ge_atTop 0] with x hd hx
      have q := norm_second_le (tilted_quadrant h0 h1 hx).1
      have h2 : ‖1 - (-1 : ℂ) ^ m.natAbs * second (tilted x (ε x))‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        linarith
      simp only [Function.comp] at hd ⊢
      rw [← sub_add_cancel (tilted x (ε x) * _) (K * (1 - (-1) ^ m.natAbs * second (tilted x (ε x))))]
      refine (norm_add_le _ _).trans (add_le_add hd ?_)
      rw [norm_mul]
      gcongr
    have den : Tendsto (fun x => (tilted x (ε x) * scaled m.natAbs (tilted x (ε x)))⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp (h.congr' ?_))
      filter_upwards [eventually_ge_atTop 0] with x hx
      rw [norm_mul, norm_tilted hx]
    have := (den.zero_mul_isBoundedUnder_le num).add_const 1
    rw [zero_add] at this
    refine this.congr' ?_
    filter_upwards [h.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx x0
    have w0 : tilted x (ε x) ≠ 0 := norm_pos_iff.mp (by rwa [norm_tilted x0.le])
    have a0 : scaled m.natAbs (tilted x (ε x)) ≠ 0 := fun h => by
      rw [h, norm_zero, mul_zero] at hx
      exact lt_irrefl _ hx
    rw [besselIC_natAbs n, besselIC_natAbs m, ratio_scaled w0]
    field_simp
    ring

end EqualParity

/-! ### The denominator near the axis -/

section Denominator

lemma tendsto_min {ι : Type*} {l : Filter ι} {f g : ι → ℝ} (hf : Tendsto f l atTop)
    (hg : Tendsto g l atTop) : Tendsto (fun x => min (f x) (g x)) l atTop :=
  tendsto_atTop.mpr fun b => ((tendsto_atTop.mp hf b).and (tendsto_atTop.mp hg b)).mono
    fun _ h => le_min h.1 h.2

/-- `I_d' = (I_{d-1} + I_{d+1})/2`. -/
lemma besselIC_hasDerivAt (d : ℤ) (w : ℂ) :
    HasDerivAt (besselIC d) ((besselIC (d - 1) w + besselIC (d + 1) w) / 2) w := by
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ → ℂ, F = fun z t => ker z t * (Real.cos (d * t) : ℂ) := ⟨_, rfl⟩
  have kc (z : ℂ) : Continuous (F z) := by
    rw [hF]
    exact (ker_continuous z).mul (by fun_prop)
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := Real.pi) (F := F) (F' := fun z t => (Real.cos t : ℂ) * F z t) (x₀ := w)
    (s := Metric.ball w 1) (bound := fun _ => Real.exp (‖w‖ + 1))
    (Metric.ball_mem_nhds w one_pos) (Eventually.of_forall fun y => (kc y).aestronglyMeasurable)
    ((kc w).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => (Real.cos t : ℂ)).mul (kc w)).aestronglyMeasurable
    (Eventually.of_forall fun t _ y hy => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t _ y _ => ?_)).2
  · have h2 := h.const_mul (Real.pi : ℂ)⁻¹
    have e1 : besselIC d = fun z => (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, F z t := by
      funext z
      rw [hF]
      rfl
    have e2 : (besselIC (d - 1) w + besselIC (d + 1) w) / 2 =
        (Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..Real.pi, (Real.cos t : ℂ) * F w t := by
      have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [eq_inv_mul_iff_mul_eq₀ p0, mul_div_assoc', mul_add, pi_bessel, pi_bessel,
        ← intervalIntegral.integral_add (ker_cos_int _ _ _ _) (ker_cos_int _ _ _ _),
        ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have := Real.cos_add (d * t) t
      have h3 := Real.cos_sub (d * t) t
      have e : Real.cos (((d - 1 : ℤ) : ℝ) * t) + Real.cos (((d + 1 : ℤ) : ℝ) * t) =
          2 * (Real.cos t * Real.cos (d * t)) := by
        push_cast
        rw [sub_mul, add_mul, one_mul, this, h3]
        ring
      have e' : (Real.cos (((d - 1 : ℤ) : ℝ) * t) : ℂ) + (Real.cos (((d + 1 : ℤ) : ℝ) * t) : ℂ) =
          2 * ((Real.cos t : ℂ) * (Real.cos (d * t) : ℂ)) := by exact_mod_cast e
      rw [hF]
      simp only
      linear_combination (ker w t / 2) * e'
    rw [e1, e2]
    exact h2
  · have ny : y.re ≤ ‖w‖ + 1 := by
      have h1 := Complex.re_le_norm y
      have h2 : ‖y‖ ≤ ‖w‖ + ‖y - w‖ := by
        calc ‖y‖ = ‖w + (y - w)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖y - w‖ < 1 := by rwa [← dist_eq_norm]
      linarith
    have ny2 : -y.re ≤ ‖w‖ + 1 := by
      have h1 := (neg_le_abs y.re).trans (Complex.abs_re_le_norm y)
      have h2 : ‖y‖ ≤ ‖w‖ + ‖y - w‖ := by
        calc ‖y‖ = ‖w + (y - w)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖y - w‖ < 1 := by rwa [← dist_eq_norm]
      linarith
    have kb : ‖ker y t‖ ≤ Real.exp (‖w‖ + 1) := by
      rw [norm_ker]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
    rw [hF]
    simp only [norm_mul, Complex.norm_real]
    calc _ ≤ 1 * (Real.exp (‖w‖ + 1) * 1) := by
          gcongr
          · exact Real.abs_cos_le_one t
          · exact Real.abs_cos_le_one _
      _ = _ := by ring
  · rw [hF]
    have h : HasDerivAt (fun z => ker z t) (ker y t * (Real.cos t : ℂ)) y := by
      have := ((hasDerivAt_id' y).mul_const (Real.cos t : ℂ)).cexp
      rwa [one_mul] at this
    convert h.mul_const (Real.cos (d * t) : ℂ) using 1
    simp only
    ring

/-- For `0 ≤ Re w ≤ 1` and `Im w` large, every fixed order is `O(1/√(Im w))`. -/
lemma strip_bound (d : ℤ) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → c₀ ≤ w.im →
    ‖besselIC d w‖ ≤ 9 / √w.im := by
  have h := quadrant_bounded d.natAbs
  rw [quadrant, eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at h
  obtain ⟨R, hR⟩ := eventually_atTop.mp h
  refine ⟨max R 1, le_max_right _ _, fun w a b c => ?_⟩
  have c1 : 1 ≤ w.im := (le_max_right _ _).trans c
  have nw : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hb := hR ‖w‖ (((le_max_left _ _).trans c).trans nw) w rfl ⟨a, by linarith⟩
  rw [norm_scaled, ← besselIC_natAbs] at hb
  have p1 : 1 ≤ √(2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have e1 : 1 / 3 ≤ Real.exp (-w.re) := by
    have : Real.exp (-1) ≤ Real.exp (-w.re) := Real.exp_le_exp.mpr (by linarith)
    have e3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    refine le_trans ?_ this
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) e3
  have s0 : 0 < √w.im := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ s0]
  have : 1 * (√w.im * (1 / 3) * ‖besselIC d w‖) ≤ 3 := by
    refine le_trans ?_ hb
    gcongr
  linarith

/-- Lipschitz bound with constant `9/√c` on `0 ≤ Re w ≤ 1`, `Im w ≥ c`, for `c` large. -/
lemma lipschitz (d : ℤ) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c, c₀ ≤ c → ∀ v w : ℂ,
    (0 ≤ v.re ∧ v.re ≤ 1 ∧ c ≤ v.im) → (0 ≤ w.re ∧ w.re ≤ 1 ∧ c ≤ w.im) →
    ‖besselIC d w - besselIC d v‖ ≤ 9 / √c * ‖w - v‖ := by
  obtain ⟨a, a1, ha⟩ := strip_bound (d - 1)
  obtain ⟨b, b1, hb⟩ := strip_bound (d + 1)
  refine ⟨max a b, a1.trans (le_max_left _ _), fun c hc v w hv hw => ?_⟩
  have c0 : 0 < c := by linarith [(le_max_left a b).trans hc]
  have conv : Convex ℝ {u : ℂ | 0 ≤ u.re ∧ u.re ≤ 1 ∧ c ≤ u.im} :=
    (convex_halfSpace_re_ge 0).inter ((convex_halfSpace_re_le 1).inter (convex_halfSpace_im_ge c))
  refine conv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (besselIC_hasDerivAt d u).hasDerivWithinAt) (fun u hu => ?_) hv hw
  have k1 := ha u hu.1 hu.2.1 (((le_max_left _ _).trans hc).trans hu.2.2)
  have k2 := hb u hu.1 hu.2.1 (((le_max_right _ _).trans hc).trans hu.2.2)
  have k3 : 9 / √u.im ≤ 9 / √c := by
    gcongr
    exact hu.2.2
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  linarith [norm_add_le (besselIC (d - 1) u) (besselIC (d + 1) u)]

/-- For `c` large, depending on `m`, and `0 ≤ s ≤ 1`, `|I_m(ic) + s I_m'(ic)| ≥ s/(3√c)`. In particular
`I_m` and `I_m'` do not vanish together at `ic`. -/
lemma axis_energy (m : ℕ) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ c, c₀ ≤ c → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    s / (3 * √c) ≤ ‖besselIC m (Complex.I * c) +
      s * ((besselIC (m - 1) (Complex.I * c) + besselIC (m + 1) (Complex.I * c)) / 2)‖ := by
  have path := (tilted_tendsto (ε := fun _ => 0) (fun _ => le_rfl) fun _ => by positivity)
  have t (k : ℕ) := (scaled_tendsto k).comp path
  have ax (x : ℝ) : tilted x 0 = Complex.I * x := by rw [tilted]; simp
  have stp : Tendsto (fun x : ℝ => ‖scaled (m : ℤ) (Complex.I * x)‖ ^ 2 +
      ‖scaled ((m + 1 : ℕ) : ℤ) (Complex.I * x)‖ ^ 2) atTop (𝓝 4) := by
    have nq (x : ℝ) : ‖second (Complex.I * x)‖ = 1 := by rw [norm_second]; simp
    have par (a : ℂ) (ha : ‖a‖ = 1) : ‖1 + a‖ ^ 2 + ‖1 - a‖ ^ 2 = 4 := by
      have := parallelogram_law_with_norm ℝ (1 : ℂ) a
      rw [norm_one, ha] at this
      nlinarith
    have d1 := t m
    have d2 := t (m + 1)
    simp only [Function.comp_def, ax] at d1 d2
    have sq (u v : ℝ → ℂ) (hu : Tendsto (fun x => u x - v x) atTop (𝓝 0)) (hv : ∀ x, ‖v x‖ ≤ 2) :
        Tendsto (fun x => ‖u x‖ ^ 2 - ‖v x‖ ^ 2) atTop (𝓝 0) := by
      have l : Tendsto (fun x => ‖u x - v x‖ * (‖u x - v x‖ + 4)) atTop (𝓝 0) := by
        have := hu.norm
        rw [norm_zero] at this
        simpa using this.mul (this.add_const 4)
      refine squeeze_zero_norm (fun x => ?_) l
      rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, mul_comm]
      have a1 := abs_norm_sub_norm_le (u x) (v x)
      have a2 : |‖u x‖ + ‖v x‖| ≤ ‖u x - v x‖ + 4 := by
        rw [abs_of_nonneg (by positivity)]
        linarith [norm_sub_norm_le (u x) (v x), hv x]
      gcongr
    have bd (a : ℂ) (x : ℝ) (ha : ‖a‖ = 1) : ‖1 + a * second (Complex.I * x)‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, ha, nq]
      norm_num
    have pn (k : ℕ) : ‖(-1 : ℂ) ^ k‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
    have l := ((sq _ _ d1 fun x => bd _ x (pn _)).add (sq _ _ d2 fun x => bd _ x (pn _))).add_const 4
    rw [zero_add, zero_add] at l
    refine l.congr fun x => ?_
    have := par ((-1) ^ m * second (Complex.I * x)) (by rw [norm_mul, pn, nq, one_mul])
    rw [show 1 + (-1 : ℂ) ^ (m + 1) * second (Complex.I * x) = 1 - (-1) ^ m * second (Complex.I * x) by
      rw [pow_succ]; ring]
    linarith
  obtain ⟨R, hR⟩ := eventually_atTop.mp (stp.eventually_const_lt (by norm_num : (2 : ℝ) < 4))
  refine ⟨max (max R 1) (10 * m), (le_max_right _ _).trans (le_max_left _ _), fun c hc s s0 s1 => ?_⟩
  have c1 : 1 ≤ c := ((le_max_right _ _).trans (le_max_left _ _)).trans hc
  have cm : 10 * (m : ℝ) ≤ c := (le_max_right _ _).trans hc
  have c0 : 0 < c := by linarith
  have en := hR c (((le_max_left _ _).trans (le_max_left _ _)).trans hc)
  obtain ⟨u, hu⟩ : ∃ u, u = besselIC m (Complex.I * c) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (besselIC (m - 1) (Complex.I * c) + besselIC (m + 1) (Complex.I * c)) / 2 :=
    ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = besselIC ((m + 1 : ℕ) : ℤ) (Complex.I * c) := ⟨_, rfl⟩
  have nI : ‖Complex.I * (c : ℂ)‖ = c := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg c0.le]
  have reI : (Complex.I * (c : ℂ)).re = 0 := by simp
  have w0 : Complex.I * (c : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [nI]; exact c0)
  rw [norm_scaled, norm_scaled, nI, reI, neg_zero, Real.exp_zero, mul_one, ← hu, ← hp] at en
  have en2 : 2 < 2 * Real.pi * c * (‖u‖ ^ 2 + ‖p‖ ^ 2) := by
    have e1 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have e2 : √c ^ 2 = c := Real.sq_sqrt c0.le
    calc (2 : ℝ) < _ := en
      _ = √(2 * Real.pi) ^ 2 * √c ^ 2 * (‖u‖ ^ 2 + ‖p‖ ^ 2) := by ring
      _ = _ := by rw [e1, e2]
  have pe : p = v - m / (Complex.I * c) * u := by
    have h := besselIC_recurrence m (Complex.I * c)
    rw [hp, hv, hu, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]
    rw [Int.cast_natCast] at h
    have hI : (Complex.I * (c : ℂ)) * (Complex.I * (c : ℂ))⁻¹ = 1 := mul_inv_cancel₀ w0
    rw [div_eq_mul_inv]
    linear_combination (-(Complex.I * (c : ℂ))⁻¹ / 2) * h +
      ((besselIC (m - 1) (Complex.I * c) - besselIC (m + 1) (Complex.I * c)) / 2) * hI
  have pn : ‖p‖ ≤ ‖v‖ + ‖u‖ / 10 := by
    rw [pe]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, norm_div, nI, Complex.norm_natCast]
    have : (m : ℝ) / c ≤ 1 / 10 := by
      rw [div_le_div_iff₀ c0 (by norm_num)]
      linarith
    calc _ ≤ 1 / 10 * ‖u‖ := by gcongr
      _ = _ := by ring
  have low : 1 / (9 * c) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : ‖p‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + ‖u‖ ^ 2 / 50 := by
      calc ‖p‖ ^ 2 ≤ (‖v‖ + ‖u‖ / 10) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - ‖u‖ / 10)]
    have h2 : ‖u‖ ^ 2 + ‖p‖ ^ 2 ≤ 2.02 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
    have h3 : 2 * Real.pi * c * (‖u‖ ^ 2 + ‖p‖ ^ 2) ≤
        2 * 3.15 * c * (2.02 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by
      gcongr
      exact Real.pi_lt_d2.le
    have h4 : 0 ≤ c * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by positivity
    linarith
  have orth : (u * (starRingEnd ℂ) v).re = 0 := by
    have hI : Complex.I ^ (m : ℤ) = Complex.I * Complex.I ^ ((m : ℤ) - 1) := by
      rw [← zpow_one_add₀ Complex.I_ne_zero]
      congr 1
      ring
    have hI2 : Complex.I ^ ((m : ℤ) + 1) = -Complex.I ^ ((m : ℤ) - 1) := by
      rw [show (m : ℤ) + 1 = 2 + ((m : ℤ) - 1) by ring, zpow_add₀ Complex.I_ne_zero]
      rw [show Complex.I ^ (2 : ℤ) = -1 by exact_mod_cast Complex.I_sq]
      ring
    obtain ⟨z, hz⟩ : ∃ z, z = Complex.I ^ ((m : ℤ) - 1) := ⟨_, rfl⟩
    rw [hu, hv, besselIC_pure_imag, besselIC_pure_imag, besselIC_pure_imag, hI, hI2, ← hz]
    have : Complex.I * z * (besselJ m c : ℂ) * (starRingEnd ℂ) ((z * (besselJ (m - 1) c : ℂ) +
        -z * (besselJ (m + 1) c : ℂ)) / 2) =
        ((Complex.normSq z * besselJ m c * (besselJ (m - 1) c - besselJ (m + 1) c) / 2 : ℝ) : ℂ) *
          Complex.I := by
      simp only [map_div₀, map_add, map_mul, map_neg, Complex.conj_ofReal, map_ofNat]
      push_cast
      rw [← Complex.mul_conj]
      ring
    rw [this, Complex.re_ofReal_mul, Complex.I_re, mul_zero]
  rw [← hu, ← hv]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have exp : ‖u + s * v‖ ^ 2 = ‖u‖ ^ 2 + s ^ 2 * ‖v‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, map_mul,
      Complex.conj_ofReal, show u * (s * (starRingEnd ℂ) v) = s * (u * (starRingEnd ℂ) v) by ring,
      Complex.re_ofReal_mul, orth, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0]
    ring
  rw [exp, div_pow, mul_pow, Real.sq_sqrt c0.le]
  calc s ^ 2 / (3 ^ 2 * c) = s ^ 2 * (1 / (9 * c)) := by ring
    _ ≤ s ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) s0 s1) (sq_nonneg ‖u‖)]

lemma lower_near (m : ℕ) : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ s c : ℝ, 0 ≤ s → s ≤ 1 / 54 → c₀ ≤ c →
    s / (6 * √c) ≤ ‖besselIC m (s + Complex.I * c)‖ := by
  obtain ⟨a, a1, ha⟩ := axis_energy m
  obtain ⟨b, b1, hb⟩ := lipschitz (m - 1)
  obtain ⟨b', b1', hb'⟩ := lipschitz (m + 1)
  refine ⟨max a (max b b'), a1.trans (le_max_left _ _), fun s c s0 h hcb => ?_⟩
  have ca := (le_max_left _ _).trans hcb
  have cb := ((le_max_left _ _).trans (le_max_right _ _)).trans hcb
  have cb' := ((le_max_right _ _).trans (le_max_right _ _)).trans hcb
  have c0 : 0 < c := by linarith
  have sc : 0 < √c := Real.sqrt_pos.mpr c0
  obtain ⟨v, hv⟩ : ∃ v, v = (besselIC (m - 1) (Complex.I * c) + besselIC (m + 1) (Complex.I * c)) / 2 :=
    ⟨_, rfl⟩
  have e1 := ha c ca s s0 (by linarith)
  rw [← hv] at e1
  have dpath (σ : ℝ) : HasDerivAt (fun σ : ℝ => besselIC m (σ + Complex.I * c) - σ * v)
      ((besselIC (m - 1) (σ + Complex.I * c) + besselIC (m + 1) (σ + Complex.I * c)) / 2 - v) σ := by
    have d1 : HasDerivAt (fun σ : ℝ => (σ : ℂ) + Complex.I * c) 1 σ :=
      (Complex.ofRealCLM.hasDerivAt (x := σ)).add_const _
    have d2 := (besselIC_hasDerivAt m (σ + Complex.I * c)).comp σ d1
    have d3 := (Complex.ofRealCLM.hasDerivAt (x := σ)).mul_const v
    have d4 := d2.sub d3
    rw [mul_one, show Complex.ofRealCLM 1 * v = v by simp] at d4
    exact d4
  have mv := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := s) (C := 9 / √c * s)
    (fun σ _ => (dpath σ).hasDerivWithinAt) (fun σ hσ => ?_) s ⟨s0, le_rfl⟩
  · obtain ⟨w, hw⟩ : ∃ w : ℂ, w = s + Complex.I * c := ⟨_, rfl⟩
    rw [Complex.ofReal_zero, zero_add, zero_mul, sub_zero, sub_zero, ← hw] at mv
    rw [← hw]
    have t : ‖besselIC m (Complex.I * c) + s * v‖ ≤ ‖besselIC m w‖ +
        ‖besselIC m w - s * v - besselIC m (Complex.I * c)‖ := by
      calc _ = ‖besselIC m w - (besselIC m w - s * v - besselIC m (Complex.I * c))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have q : 9 / √c * s * s ≤ s / (6 * √c) := by
      rw [show 9 / √c * s * s = s * (9 * s) / √c by ring,
        show s / (6 * √c) = s * (1 / 6) / √c by field_simp]
      gcongr
      linarith
    have q2 : s / (3 * √c) = s / (6 * √c) + s / (6 * √c) := by
      field_simp
      ring
    linarith
  · have m1 := hb c cb (Complex.I * c) (σ + Complex.I * c) (by simp) (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      refine ⟨by linarith [hσ.1], by linarith [hσ.2], by linarith⟩)
    have m2 := hb' c cb' (Complex.I * c) (σ + Complex.I * c) (by simp) (by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      refine ⟨by linarith [hσ.1], by linarith [hσ.2], by linarith⟩)
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hσ.1] at m1 m2
    have m3 : 9 / √c * σ ≤ 9 / √c * s := by gcongr; exact hσ.2.le
    rw [hv, ← sub_div, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos, add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    linarith

/-- For `|w|` large in the closed first quadrant, `√(2π|w|) e^{-Re w} |I_m(w)| ≥ κ min(1, Re w)` with
some `κ > 0` depending on `m`. In particular `I_m(w) ≠ 0` there when `Re w > 0`. -/
theorem scaled_lower (m : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ w in quadrant, κ * min 1 w.re ≤ ‖scaled m w‖ := by
  obtain ⟨a, a1, ha⟩ := lower_near m
  obtain ⟨η, hη⟩ : ∃ η, η = (1 - Real.exp (-(2 * (1 / 54)))) / 2 := ⟨_, rfl⟩
  have η0 : 0 < η := by
    have : Real.exp (-(2 * (1 / 54))) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by norm_num)
    rw [hη]
    linarith
  refine ⟨min (1 / 18) η, lt_min (by norm_num) η0, ?_⟩
  have nt : Tendsto (fun w : ℂ => ‖w‖) quadrant atTop := norm_tendsto_rightHalf.mono_left quadrant_le
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp (scaled_tendsto m)).eventually_le_const η0,
    nt.eventually_ge_atTop (a + 1),
    (mem_inf_of_right (mem_principal_self _) : {w : ℂ | 0 ≤ w.re ∧ 0 ≤ w.im} ∈ quadrant)]
    with w h1 h2 h3
  obtain ⟨s, hs⟩ : ∃ s, s = w.re := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = w.im := ⟨_, rfl⟩
  have s0 : 0 ≤ s := hs ▸ h3.1
  rw [← hs]
  rcases le_total s (1 / 54) with h | h
  · -- near the axis
    have hcb : a ≤ c := by
      have := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_nonneg h3.1, abs_of_nonneg h3.2, ← hs, ← hc] at this
      linarith
    have low := ha s c s0 h hcb
    have wse : (s : ℂ) + Complex.I * c = w := by
      rw [hs, hc, mul_comm]
      exact Complex.re_add_im w
    rw [wse] at low
    have sc : 0 < √c := Real.sqrt_pos.mpr (by linarith)
    rw [norm_scaled, ← hs]
    have p1 : 1 ≤ √(2 * Real.pi) := by
      rw [Real.one_le_sqrt]
      linarith [Real.pi_gt_three]
    have nw : √c ≤ √‖w‖ := Real.sqrt_le_sqrt (hc ▸ (le_abs_self _).trans (Complex.abs_im_le_norm w))
    have e3 : 1 / 3 ≤ Real.exp (-s) := by linarith [Real.add_one_le_exp (-s)]
    calc min (1 / 18) η * min 1 s ≤ 1 / 18 * s := by
          gcongr
          · exact min_le_left _ _
          · exact min_le_right _ _
      _ = 1 * (√c * (1 / 3) * (s / (6 * √c))) := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  · -- away from the axis
    have n1 : ‖second w‖ ≤ Real.exp (-(2 * (1 / 54))) := by
      rw [norm_second, ← hs]
      exact Real.exp_le_exp.mpr (by linarith)
    have n2 : 1 - ‖second w‖ ≤ ‖1 + (-1 : ℂ) ^ m * second w‖ := by
      have := norm_sub_le (1 + (-1 : ℂ) ^ m * second w) ((-1 : ℂ) ^ m * second w)
      rw [add_sub_cancel_right, norm_one, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul] at this
      linarith
    have n3 := norm_sub_norm_le (1 + (-1 : ℂ) ^ m * second w) (scaled m w)
    rw [norm_sub_rev] at n3
    calc min (1 / 18) η * min 1 s ≤ η * 1 := by
          gcongr
          · exact min_le_right _ _
          · exact min_le_left _ _
      _ ≤ _ := by linarith

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

/-- Orders of equal parity with `|n| ≠ |m|`: `x² ε(x) → ∞` suffices, and then the limit is `1`. -/
theorem even_ratio_sufficient {n m : ℤ} (hnm : Even (n - m)) (hne : n.natAbs ≠ m.natAbs)
    (h : Tendsto (fun x => x ^ 2 * ε x) atTop atTop) :
    Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x))) atTop (𝓝 1) := by
  have key : Tendsto (fun x => x * ‖scaled m.natAbs (tilted x (ε x))‖) atTop atTop := by
    obtain ⟨κ, κ0, hκ⟩ := scaled_lower m.natAbs
    have l : Tendsto (fun x => κ * min x (2 / Real.pi * (x ^ 2 * ε x))) atTop atTop :=
      (tendsto_min tendsto_id (h.const_mul_atTop (by positivity))).const_mul_atTop κ0
    refine tendsto_atTop_mono' _ ?_ l
    filter_upwards [(tilted_tendsto h0 h1).eventually hκ, eventually_gt_atTop 0] with x hx x0
    rw [tilted_re] at hx
    have j := Real.mul_le_sin (h0 x) (h1 x)
    calc κ * min x (2 / Real.pi * (x ^ 2 * ε x)) ≤ κ * (x * min 1 (x * Real.sin (ε x))) := by
          rw [mul_min_of_nonneg _ _ x0.le, mul_one]
          refine mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) κ0.le
          calc 2 / Real.pi * (x ^ 2 * ε x) = x * (x * (2 / Real.pi * ε x)) := by ring
            _ ≤ _ := by gcongr
      _ = x * (κ * min 1 (x * Real.sin (ε x))) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨L, hL⟩ := (even_ratio_iff h0 h1 hnm hne).mpr ((scaled_iff m).mp key)
  exact ratio_limit_one h0 h1 hL ▸ hL

/-- Conversely, for `n - m` even and `|n| ≠ |m|`, if the ratio has a finite limit then `x² ε(x) → ∞`
along the zeros of `J_m`. -/
theorem even_ratio_necessary {n m : ℤ} (hnm : Even (n - m)) (hne : n.natAbs ≠ m.natAbs)
    (h : ∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
      atTop (𝓝 L)) :
    Tendsto (fun x => x ^ 2 * ε x) (atTop ⊓ 𝓟 {x | besselJ m x = 0}) atTop := by
  have q := (even_ratio_iff h0 h1 hnm hne).mp h
  obtain ⟨b, b1, hb⟩ := lipschitz m
  have l : Tendsto (fun x => min x (1 / 13 * (x * √x * Real.exp (-(x * Real.sin (ε x))) *
      ‖besselIC m (tilted x (ε x))‖))) (atTop ⊓ 𝓟 {x | besselJ m x = 0}) atTop :=
    (tendsto_min tendsto_id (q.const_mul_atTop (by norm_num))).mono_left inf_le_left
  refine tendsto_atTop_mono' _ ?_ l
  filter_upwards [mem_inf_of_left (Ici_mem_atTop (2 * b)), mem_inf_of_right (mem_principal_self _)]
    with x hx hz
  have hx' : 2 * b ≤ x := hx
  have x1 : 1 ≤ x := by linarith
  have x0 : 0 < x := by linarith
  have e0 := h0 x
  rcases le_total 1 (x * ε x) with hc | hc
  · calc _ ≤ x := min_le_left _ _
      _ ≤ x * (x * ε x) := le_mul_of_one_le_right x0.le hc
      _ = _ := by ring
  refine (min_le_right _ _).trans ?_
  have e1 : ε x ≤ 1 := by nlinarith
  have c2 : 1 / 2 ≤ Real.cos (ε x) := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := ε x)]
  have sn : 0 ≤ Real.sin (ε x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi e0 (by linarith [h1 x, Real.pi_pos])
  have sl := Real.sin_le e0
  have z : besselIC m (Complex.I * x) = 0 := by
    rw [besselIC_pure_imag, show besselJ m x = 0 from hz]
    simp
  have li := hb (x / 2) (by linarith) (Complex.I * x) (tilted x (ε x)) (by
      simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
        Complex.mul_im]
      refine ⟨by linarith, by linarith, by linarith⟩) (by
      rw [tilted_re, tilted_im]
      refine ⟨by positivity, le_trans (by gcongr) hc, by nlinarith⟩)
  rw [z, sub_zero] at li
  have df : ‖tilted x (ε x) - Complex.I * x‖ ≤ x * ε x := by
    have e : tilted x (ε x) - Complex.I * x =
        Complex.I * x * (Complex.exp (Complex.I * ((-ε x : ℝ) : ℂ)) - 1) := by
      rw [tilted, Complex.ofReal_neg, mul_neg]
      ring
    rw [e, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg x0.le]
    gcongr
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg e0]
  have sx : 0 < √x := Real.sqrt_pos.mpr x0
  have hs2 : √x ≤ 13 / 9 * √(x / 2) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have s2 : 0 < √(x / 2) := Real.sqrt_pos.mpr (by positivity)
  have ex : Real.exp (-(x * Real.sin (ε x))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ x * Real.sin (ε x) := by positivity
    linarith)
  calc _ ≤ 1 / 13 * (x * (13 / 9 * √(x / 2)) * 1 * (9 / √(x / 2) * (x * ε x))) := by
        gcongr
        exact li.trans (by gcongr)
    _ = _ := by field_simp

end Denominator

/-! ### Power paths -/

section Power

variable {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
include hc ha

/-- `c x^{-a}` cut off to `[0, π/2]`, which changes nothing for large `x`. -/
lemma power_cut : ∃ ε : ℝ → ℝ, (∀ x, 0 ≤ ε x) ∧ (∀ x, ε x ≤ Real.pi / 2) ∧
    ∀ᶠ x in atTop, ε x = c * x ^ (-a) := by
  refine ⟨fun x => max 0 (min (Real.pi / 2) (c * x ^ (-a))), fun x => le_max_left _ _,
    fun x => max_le (by positivity) (min_le_left _ _), ?_⟩
  have l : Tendsto (fun x : ℝ => c * x ^ (-a)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop ha).const_mul c
  filter_upwards [l.eventually_le_const (by positivity : 0 < Real.pi / 2), eventually_ge_atTop 0]
    with x h1 h2
  rw [min_eq_right h1, max_eq_right (by positivity)]

omit ha in
lemma power_growth (k : ℕ) {l : Filter ℝ} [l.NeBot] (hl : l ≤ atTop) :
    Tendsto (fun x => x ^ k * (c * x ^ (-a))) l atTop ↔ a < k := by
  have e : ∀ᶠ x : ℝ in l, x ^ k * (c * x ^ (-a)) = c * x ^ (k - a) := by
    filter_upwards [hl (eventually_gt_atTop 0)] with x hx
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_natCast]
    ring
  rw [tendsto_congr' e]
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, h1, h2⟩ := ((h.eventually_gt_atTop c).and (hl (eventually_ge_atTop 1))).exists
    have := Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith : (k : ℝ) - a ≤ 0)
    nlinarith
  · intro h
    exact ((tendsto_rpow_atTop (sub_pos.mpr h)).const_mul_atTop hc).mono_left hl

/-- Along `w = i x exp(-i c x^{-a})`, `c, a > 0`, and for `n - m` odd, `I_n/I_m` has a finite limit
exactly when `a < 1`. -/
theorem power_odd {n m : ℤ} (hnm : Odd (n - m)) :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (c * x ^ (-a))) /
      besselIC m (tilted x (c * x ^ (-a)))) atTop (𝓝 L)) ↔ a < 1 := by
  obtain ⟨ε, h0, h1, he⟩ := power_cut hc ha
  have g := power_growth (a := a) hc 1 (l := atTop) le_rfl
  simp only [pow_one, Nat.cast_one] at g
  rw [← g, ← tendsto_congr' (he.mono fun x h => show x * ε x = _ by rw [h]), ← odd_ratio_iff h0 h1 hnm]
  exact exists_congr fun L => tendsto_congr' (he.mono fun x h => by simp only [h])

/-- Along the same path, for `n - m` even and `|n| ≠ |m|`, the ratio has a finite limit exactly when
`a < 2`. For `1 ≤ a < 2` equal parities converge and opposite parities do not. -/
theorem power_even {n m : ℤ} (hnm : Even (n - m)) (hne : n.natAbs ≠ m.natAbs) :
    (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (c * x ^ (-a))) /
      besselIC m (tilted x (c * x ^ (-a)))) atTop (𝓝 L)) ↔ a < 2 := by
  obtain ⟨ε, h0, h1, he⟩ := power_cut hc ha
  have cg : (∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (c * x ^ (-a))) /
      besselIC m (tilted x (c * x ^ (-a)))) atTop (𝓝 L)) ↔
      ∃ L : ℂ, Tendsto (fun x => besselIC n (tilted x (ε x)) / besselIC m (tilted x (ε x)))
        atTop (𝓝 L) :=
    exists_congr fun L => tendsto_congr' (he.mono fun x h => by simp only [h])
  rw [cg]
  have eq : (fun x => x ^ 2 * ε x) =ᶠ[atTop] fun x => x ^ 2 * (c * x ^ (-a)) :=
    he.mono fun x h => show x ^ 2 * ε x = _ by rw [h]
  constructor
  · intro h
    have nb : (atTop ⊓ 𝓟 {x : ℝ | besselJ m x = 0}).NeBot := by
      refine frequently_mem_iff_neBot.mp (frequently_atTop.mpr fun R => ?_)
      obtain ⟨x, hx, hz, _⟩ := besselJ_exists_simple_zero m (a := max R (2 * |(m : ℝ)| + 1))
        (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
      exact ⟨x, (le_max_left _ _).trans hx.1.le, hz⟩
    have g := (power_growth (a := a) hc 2 (l := atTop ⊓ 𝓟 {x : ℝ | besselJ m x = 0}) inf_le_left).mp
      ((even_ratio_necessary h0 h1 hnm hne h).congr' (eq.filter_mono inf_le_left))
    exact_mod_cast g
  · intro h
    exact ⟨1, even_ratio_sufficient h0 h1 hnm hne (((power_growth (a := a) hc 2 (l := atTop)
      le_rfl).mpr (by exact_mod_cast h)).congr' eq.symm)⟩

end Power

/-! ### Pairings with a cutoff -/

section Pairing

lemma norm_sq_int (F : Finset ℤ) (b : ℤ → ℂ) :
    ∫ t in (-Real.pi)..Real.pi, ‖∑ d ∈ F, b d * Complex.exp (Complex.I * d * t)‖ ^ 2 =
      2 * Real.pi * ∑ d ∈ F, ‖b d‖ ^ 2 := by
  have e (t : ℝ) : ((‖∑ d ∈ F, b d * Complex.exp (Complex.I * d * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ d ∈ F, ∑ k ∈ F, b d * (starRingEnd ℂ) (b k) *
        Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
      map_intCast, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h : ((∫ t in (-Real.pi)..Real.pi,
      ‖∑ d ∈ F, b d * Complex.exp (Complex.I * d * t)‖ ^ 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ∑ d ∈ F, ‖b d‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun d _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [intervalIntegral.integral_finsetSum fun d _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [intervalIntegral.integral_const_mul]
    rw [Finset.sum_eq_single d]
    · have := integral_exp_int_mul_I (d - d)
      rw [ite_eq_left (sub_self d)] at this
      push_cast at this
      rw [this, Complex.mul_conj']
      ring
    · intro k _ hk
      have := integral_exp_int_mul_I (d - k)
      rw [ite_eq_right (sub_ne_zero.mpr hk.symm)] at this
      push_cast at this
      rw [this, mul_zero]
    · exact fun h => absurd hd h
  exact_mod_cast h

lemma sin_sum_bound (F : Finset ℤ) (b : ℤ → ℂ) :
    ∫ t in (0 : ℝ)..Real.pi, ‖∑ d ∈ F, b d * (Real.sin (d * t) : ℂ)‖ ^ 2 ≤
      Real.pi * ∑ d ∈ F, ‖b d‖ ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ → ℂ, T = fun t : ℝ => ∑ d ∈ F, b d * Complex.exp (Complex.I * d * t) := ⟨_, rfl⟩
  have Tc : Continuous T := by rw [hT]; fun_prop
  have Ti (a b : ℝ) : IntervalIntegrable (fun t => ‖T t‖ ^ 2) volume a b :=
    (Tc.norm.pow 2).intervalIntegrable _ _
  have Tn : Continuous fun t => ‖T (-t)‖ ^ 2 := (Tc.comp continuous_neg).norm.pow 2
  have pt (t : ℝ) : ‖∑ d ∈ F, b d * (Real.sin (d * t) : ℂ)‖ ^ 2 ≤ (‖T t‖ ^ 2 + ‖T (-t)‖ ^ 2) / 2 := by
    have e : ∑ d ∈ F, b d * (Real.sin (d * t) : ℂ) = (T t - T (-t)) / (2 * Complex.I) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero), hT, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      have h1 : Complex.I * d * t = ((d * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : Complex.I * d * ((-t : ℝ) : ℂ) = ((-(d * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, div_pow]
    have := norm_sub_le (T t) (T (-t))
    have h2 : ‖T t - T (-t)‖ ^ 2 ≤ (‖T t‖ + ‖T (-t)‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖T t‖ - ‖T (-t)‖)]
  have m := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((((Ti 0 Real.pi).add (Tn.intervalIntegrable _ _)).div_const 2)) fun t _ => pt t
  refine m.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (Ti _ _) (Tn.intervalIntegrable _ _)]
  have r := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) fun t => ‖T t‖ ^ 2
  rw [neg_zero] at r
  have s := intervalIntegral.integral_add_adjacent_intervals (Ti (-Real.pi) 0) (Ti 0 Real.pi)
  have p := norm_sq_int F b
  rw [r, add_comm, s, hT, p]
  ring

/-- The cutoff sum paired with a `C¹` function of period `2π` differs from `(∑_{|d| ≤ N} c_d) I_0(w)`,
`c_d = ∫ f(t) e^{idt} dt` over `[-π,π]`, by at most `B (e^{Re w} |w|^{-2/3} + |w|^{-1/2})` for every
cutoff `N` and every `w ≠ 0` with `Re w ≥ 0`. The constant `B` depends only on `f`. -/
theorem pair_bound {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (w : ℂ), w ≠ 0 → 0 ≤ w.re →
      ‖pair f (rawSum N w) - (∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d) * besselIC 0 w‖ ≤
        B * (Real.exp w.re * ‖w‖ ^ (-(2 / 3) : ℝ) + 1 / √‖w‖) := by
  have sm := summable_sq_moment (hf.continuous_deriv le_rfl)
  obtain ⟨A, hA⟩ : ∃ A, A = ∑' d : ℤ, ‖moment (deriv f) d‖ ^ 2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact tsum_nonneg fun _ => by positivity
  refine ⟨5 * (Real.pi * A) + 150, by positivity, fun N w hw hr => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Finset.Icc (-(N : ℤ)) N := ⟨_, rfl⟩
  have hB : ∑ d ∈ F, ‖(d : ℂ) * moment f d‖ ^ 2 ≤ A := by
    rw [hA]
    refine le_trans (le_of_eq ?_) (sm.sum_le_tsum F fun _ _ => by positivity)
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [moment_deriv hf hp, neg_mul, norm_neg, mul_assoc, norm_mul Complex.I, Complex.norm_I, one_mul]
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => ∑ d ∈ F, moment f d * ((Real.cos (d * t) : ℂ) - 1))
      (∑ d ∈ F, -((d : ℂ) * moment f d) * (Real.sin (d * t) : ℂ)) t := by
    refine HasDerivAt.fun_sum fun d _ => ?_
    have h : HasDerivAt (fun t : ℝ => Real.cos (d * t)) (-Real.sin (d * t) * (d * 1)) t :=
      HasDerivAt.comp (h₂ := Real.cos) t (Real.hasDerivAt_cos (d * t))
        ((hasDerivAt_id' t).const_mul (d : ℝ))
    convert (h.ofReal_comp.sub_const 1).const_mul (moment f d) using 1
    push_cast
    ring
  have b := vanishing_bound hd (by fun_prop) (by simp) (B := Real.pi * A) ?_ hw hr
  · have e : ∫ t in (0 : ℝ)..Real.pi, (∑ d ∈ F, moment f d * ((Real.cos (d * t) : ℂ) - 1)) * ker w t =
        Real.pi * (pair f (rawSum N w) - (∑ d ∈ F, moment f d) * besselIC 0 w) := by
      rw [pair_rawSum hf.continuous, ← hF, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
      simp only [Finset.sum_mul]
      rw [intervalIntegral.integral_finsetSum (f := fun (d : ℤ) (t : ℝ) =>
        moment f d * ((Real.cos (d * t) : ℂ) - 1) * ker w t) fun d _ =>
        ((by fun_prop : Continuous fun t : ℝ => moment f d * ((Real.cos (d * t) : ℂ) - 1)).mul
          (ker_continuous w)).intervalIntegrable _ _]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [show (Real.pi : ℂ) * (moment f d * besselIC d w - moment f d * besselIC 0 w) =
        moment f d * (Real.pi * besselIC d w - Real.pi * besselIC 0 w) by ring, pi_bessel, pi_bessel,
        ← intervalIntegral.integral_sub (ker_cos_int _ _ _ _) (ker_cos_int _ _ _ _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, Complex.ofReal_one]
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hF] at b
    refine le_trans ?_ b
    exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [Real.pi_gt_three])
  · refine (sin_sum_bound F fun d => -((d : ℂ) * moment f d)).trans ?_
    simp only [norm_neg]
    gcongr

/-- Let `f` be `C¹` with period `2π` and `Re w_i → +∞` along any filter. The pairing with the cutoff
sum divided by `I_0(w_i)` tends to `2π f(0)` as `(N, i)` tends to infinity jointly, with no relation
between `N` and `i`. -/
theorem pairing_joint {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atTop) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    Tendsto (fun p : ℕ × ι => pair f (normSum p.1 (w p.2))) (atTop ×ˢ l) (𝓝 (2 * Real.pi * f 0)) := by
  obtain ⟨B, B0, hB⟩ := pair_bound hf hp
  have hn : Tendsto (fun i => ‖w i‖) l atTop :=
    tendsto_atTop_mono (fun i => (le_abs_self _).trans (Complex.abs_re_le_norm (w i))) h
  have s0 := (scaled_large h 0).norm
  rw [norm_one] at s0
  have err : Tendsto (fun i => 8 * B * (‖w i‖ ^ (-(1 / 6) : ℝ) + Real.exp (-(w i).re))) l (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hn).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h)).const_mul (8 * B)
    simpa using this
  have z : Tendsto (fun p : ℕ × ι => pair f (normSum p.1 (w p.2)) -
      ∑ d ∈ Finset.Icc (-(p.1 : ℤ)) p.1, moment f d) (atTop ×ˢ l) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (err.comp tendsto_snd)
    have ev : ∀ᶠ i in l, ∀ N : ℕ, ‖pair f (normSum N (w i)) -
        ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d‖ ≤
          8 * B * (‖w i‖ ^ (-(1 / 6) : ℝ) + Real.exp (-(w i).re)) := by
      filter_upwards [h.eventually_gt_atTop 0, s0.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)]
        with i hi hs N
      have w0 : w i ≠ 0 := fun h => by simp [h] at hi
      have nw := norm_pos_iff.mpr w0
      have sw := Real.sqrt_pos.mpr nw
      have hb := hB N (w i) w0 hi.le
      have hs' : 1 / 2 < √(2 * Real.pi) * (√‖w i‖ * Real.exp (-(w i).re) * ‖besselIC 0 (w i)‖) := by
        have := hs
        rw [Nat.cast_zero, norm_scaled] at this
        exact this
      have I0 : 0 < ‖besselIC 0 (w i)‖ := by
        rcases (norm_nonneg (besselIC 0 (w i))).eq_or_lt with h | h
        · rw [← h] at hs'
          norm_num at hs'
        · exact h
      have p4 : √(2 * Real.pi) ≤ 4 := by
        rw [Real.sqrt_le_left (by norm_num)]
        linarith [Real.pi_lt_four]
      have low : 1 ≤ 8 * (√‖w i‖ * Real.exp (-(w i).re) * ‖besselIC 0 (w i)‖) := by
        have : √(2 * Real.pi) * (√‖w i‖ * Real.exp (-(w i).re) * ‖besselIC 0 (w i)‖) ≤
            4 * (√‖w i‖ * Real.exp (-(w i).re) * ‖besselIC 0 (w i)‖) := by gcongr
        linarith
      have e : pair f (normSum N (w i)) - ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d =
          (pair f (rawSum N (w i)) - (∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d) * besselIC 0 (w i)) /
            besselIC 0 (w i) := by
        rw [pair_normSum_eq_div, sub_div, mul_div_cancel_right₀ _ (norm_pos_iff.mp I0)]
      rw [e, norm_div, div_le_iff₀ I0]
      have ex' : Real.exp (w i).re * Real.exp (-(w i).re) = 1 := by rw [← Real.exp_add]; simp
      have rs := rpow_sixth nw
      calc _ ≤ B * (Real.exp (w i).re * ‖w i‖ ^ (-(2 / 3) : ℝ) + 1 / √‖w i‖) * 1 := by
            rw [mul_one]; exact hb
        _ ≤ B * (Real.exp (w i).re * ‖w i‖ ^ (-(2 / 3) : ℝ) + 1 / √‖w i‖) *
            (8 * (√‖w i‖ * Real.exp (-(w i).re) * ‖besselIC 0 (w i)‖)) := by gcongr
        _ = 8 * B * ((Real.exp (w i).re * Real.exp (-(w i).re)) * (‖w i‖ ^ (-(2 / 3) : ℝ) * √‖w i‖) +
            (1 / √‖w i‖ * √‖w i‖) * Real.exp (-(w i).re)) * ‖besselIC 0 (w i)‖ := by ring
        _ = _ := by rw [ex', rs, one_mul, one_div_mul_cancel sw.ne', one_mul]
    exact (tendsto_snd.eventually ev).mono fun p hp => hp p.1
  have lim := z.add ((tendsto_Icc_sum (hasSum_moment_zero hf hp)).comp (tendsto_fst (f := atTop) (g := l)))
  rw [zero_add] at lim
  refine lim.congr fun p => ?_
  simp only [Function.comp, sub_add_cancel]

/-- Under the hypotheses of `pairing_joint` both iterated limits exist and have the same value. -/
theorem pairing_iterated {ι : Type*} {l : Filter ι} {w : ι → ℂ}
    (h : Tendsto (fun i => (w i).re) l atTop) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    IteratedLimit (fun (N : ℕ) i => pair f (normSum N (w i))) atTop l (2 * Real.pi * f 0) ∧
    IteratedLimit (fun i (N : ℕ) => pair f (normSum N (w i))) l atTop (2 * Real.pi * f 0) := by
  constructor
  · refine ⟨fun N => ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d, Eventually.of_forall fun N => ?_,
      tendsto_Icc_sum (hasSum_moment_zero hf hp)⟩
    have : Tendsto (fun i => ∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d * mode d (w i)) l
        (𝓝 (∑ d ∈ Finset.Icc (-(N : ℤ)) N, moment f d * 1)) :=
      tendsto_finsetSum _ fun d _ => (ratio_large h d 0).2.const_mul _
    simp only [mul_one] at this
    exact this.congr fun i => (pair_normSum hf.continuous N (w i)).symm
  · refine ⟨fun i => pair f (fun t => Complex.exp (w i * Real.cos t) / besselIC 0 (w i)),
      Eventually.of_forall fun i => cutoff_limit hf.continuous (w i), ?_⟩
    rw [Metric.tendsto_nhds]
    intro e he
    have j := (Metric.tendsto_nhds.mp (pairing_joint h hf hp)) (e / 2) (half_pos he)
    obtain ⟨p, hp1, q, hq, hpq⟩ := eventually_prod_iff.mp j
    filter_upwards [hq] with i hi
    have c := (cutoff_limit hf.continuous (w i)).dist
      (tendsto_const_nhds (x := (2 * Real.pi * f 0 : ℂ)))
    exact (le_of_tendsto c (hp1.mono fun N hN => (hpq hN hi).le)).trans_lt (half_lt_self he)

variable {ε : ℝ → ℝ} (h0 : ∀ x, 0 ≤ ε x) (h1 : ∀ x, ε x ≤ Real.pi / 2)
include h0 h1

/-- If `x ε(x)` does not tend to infinity, the test function `e^{-it}` has no finite joint limit and
no finite iterated limit in either order. -/
theorem first_mode_fails (h : ¬ Tendsto (fun x => x * ε x) atTop atTop) (L : ℂ) :
    let P := fun (N : ℕ) (x : ℝ) =>
      pair (fun t => Complex.exp (-(Complex.I * (1 : ℤ) * t))) (normSum N (tilted x (ε x)))
    ¬ Tendsto (fun p : ℕ × ℝ => P p.1 p.2) (atTop ×ˢ atTop) (𝓝 L) ∧
      ¬ IteratedLimit P atTop atTop L ∧ ¬ IteratedLimit (fun x N => P N x) atTop atTop L := by
  intro P
  have eq (N : ℕ) (hN : 1 ≤ N) (x : ℝ) : P N x = 2 * Real.pi * mode 1 (tilted x (ε x)) :=
    pair_exp_normSum (k := 1) (by simpa using hN) _
  have no (M : ℂ) : ¬ Tendsto (fun x => 2 * Real.pi * mode 1 (tilted x (ε x))) atTop (𝓝 M) := by
    intro hM
    refine h ((odd_ratio_iff h0 h1 (n := 1) (m := 0) (by decide)).mp ⟨M / (2 * Real.pi), ?_⟩)
    refine (hM.div_const (2 * Real.pi : ℂ)).congr fun x => ?_
    have : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [mul_div_cancel_left₀ _ this, mode]
  refine ⟨fun hj => ?_, fun ⟨g, hg, _⟩ => ?_, fun ⟨g, hg, hl⟩ => ?_⟩
  · rw [Metric.tendsto_nhds] at hj
    refine no L (Metric.tendsto_nhds.mpr fun e he => ?_)
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.mp (hj e he)
    obtain ⟨N, hN, hN1⟩ := (hp.and (eventually_ge_atTop 1)).exists
    filter_upwards [hq] with x hx
    rw [← eq N hN1]
    exact hpq hN hx
  · obtain ⟨N, hN, hN1⟩ := (hg.and (eventually_ge_atTop 1)).exists
    exact no _ (hN.congr fun x => eq N hN1 x)
  · refine no L (hl.congr' ?_)
    filter_upwards [hg] with x hx
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun N hN => (eq N hN x).symm))

/-- For a tilt function with values in `[0, π/2]`, each of the three limits exists with value `2π f(0)`
for every `C¹` function `f` of period `2π` exactly when `x ε(x) → ∞`. -/
theorem pairing_iff :
    List.TFAE [Tendsto (fun x => x * ε x) atTop atTop,
      ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → Function.Periodic f (2 * Real.pi) →
        Tendsto (fun p : ℕ × ℝ => pair f (normSum p.1 (tilted p.2 (ε p.2)))) (atTop ×ˢ atTop)
          (𝓝 (2 * Real.pi * f 0)),
      ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → Function.Periodic f (2 * Real.pi) →
        IteratedLimit (fun (N : ℕ) (x : ℝ) => pair f (normSum N (tilted x (ε x)))) atTop atTop
          (2 * Real.pi * f 0),
      ∀ f : ℝ → ℂ, ContDiff ℝ 1 f → Function.Periodic f (2 * Real.pi) →
        IteratedLimit (fun (x : ℝ) (N : ℕ) => pair f (normSum N (tilted x (ε x)))) atTop atTop
          (2 * Real.pi * f 0)] := by
  have big (h : Tendsto (fun x => x * ε x) atTop atTop) :
      Tendsto (fun x => (tilted x (ε x)).re) atTop atTop := by
    simp only [tilted_re]
    exact (tilt_iff h0 h1).mp h
  have c1 : ContDiff ℝ 1 fun t : ℝ => Complex.exp (-(Complex.I * (1 : ℤ) * t)) := by
    have : ContDiff ℝ 1 fun t : ℝ => (t : ℂ) := Complex.ofRealCLM.contDiff
    fun_prop
  have per : Function.Periodic (fun t : ℝ => Complex.exp (-(Complex.I * (1 : ℤ) * t)))
      (2 * Real.pi) := fun t => by
    simp only
    rw [show -(Complex.I * (1 : ℤ) * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      -(Complex.I * (1 : ℤ) * t) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  tfae_have 1 → 2 := fun h f hf hp => pairing_joint (big h) hf hp
  tfae_have 1 → 3 := fun h f hf hp => (pairing_iterated (big h) hf hp).1
  tfae_have 1 → 4 := fun h f hf hp => (pairing_iterated (big h) hf hp).2
  tfae_have 2 → 1 := fun h => by
    by_contra hn
    exact (first_mode_fails h0 h1 hn _).1 (h _ c1 per)
  tfae_have 3 → 1 := fun h => by
    by_contra hn
    exact (first_mode_fails h0 h1 hn _).2.1 (h _ c1 per)
  tfae_have 4 → 1 := fun h => by
    by_contra hn
    exact (first_mode_fails h0 h1 hn _).2.2 (h _ c1 per)
  tfae_finish

/-- If `x ε(x) → ∞`, the bound `I_0(Re w)/|I_0(w)|` on the modes behaves like `1/√(sin ε(x))`. -/
theorem modeBound_path (h : Tendsto (fun x => x * ε x) atTop atTop) :
    Tendsto (fun x => modeBound (tilted x (ε x)) * √(Real.sin (ε x))) atTop (𝓝 1) := by
  have hs := (tilt_iff h0 h1).mp h
  have a1 := (scaled_large (w := fun x => ((x * Real.sin (ε x) : ℝ) : ℂ)) (by simpa only [Complex.ofReal_re] using hs) 0).norm
  have a2 := (scaled_large (w := fun x => tilted x (ε x)) (by simpa only [tilted_re] using hs) 0).norm
  have := a1.div a2 (by simp)
  rw [norm_one, div_one] at this
  refine this.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0, eventually_gt_atTop 0,
    a2.eventually_ne (by simp : ‖(1 : ℂ)‖ ≠ 0)] with x hx x0 ne
  have sp : 0 < Real.sin (ε x) := pos_of_mul_pos_right hx x0.le
  have c0 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Pi.div_apply, Nat.cast_zero] at ne ⊢
  rw [norm_scaled, norm_tilted x0.le, tilted_re] at ne
  rw [norm_scaled (w := tilted x (ε x)), norm_scaled, norm_tilted x0.le, Complex.norm_real,
    Real.norm_of_nonneg hx.le, Complex.ofReal_re, modeBound, tilted_re, Real.sqrt_mul x0.le]
  have sx : √x ≠ 0 := (Real.sqrt_pos.mpr x0).ne'
  have ex := (Real.exp_pos (-(x * Real.sin (ε x)))).ne'
  have i0 : ‖besselIC 0 (tilted x (ε x))‖ ≠ 0 := fun h => ne (by rw [h]; ring)
  field_simp

/-- If `x ε(x) → ∞` and `ε(x) → 0`, that bound diverges, although the limits of `pairing_iff` hold. -/
theorem modeBound_diverges (h : Tendsto (fun x => x * ε x) atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto (fun x => modeBound (tilted x (ε x))) atTop atTop := by
  have hs := (tilt_iff h0 h1).mp h
  have m := modeBound_path h0 h1 h
  have r : Tendsto (fun x => √(Real.sin (ε x))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Real.continuous_sqrt.comp Real.continuous_sin).continuousAt.tendsto.comp hε
      simp only [Function.comp_apply, Real.sin_zero, Real.sqrt_zero] at this
      exact this
    · filter_upwards [hs.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx x0
      exact Real.sqrt_pos.mpr (pos_of_mul_pos_right hx x0.le)
  refine (m.pos_mul_atTop one_pos r.inv_tendsto_nhdsGT_zero).congr' ?_
  filter_upwards [r.eventually self_mem_nhdsWithin] with x hx
  have : √(Real.sin (ε x)) ≠ 0 := (Set.mem_Ioi.mp hx).ne'
  simp only [Pi.inv_apply]
  field_simp

end Pairing

/-! ### The axis with the zeros of `I_0` removed -/

section Axis

open Polynomial

/-- `I_k = S_k(1/w) I_1` wherever `I_0(w) = 0`. -/
def lommel : ℕ → ℂ[X]
  | 0 => 0
  | 1 => 1
  | k + 2 => lommel k - C (2 * ((k : ℂ) + 1)) * X * lommel (k + 1)

lemma lommel_eval {w : ℂ} (hw : w ≠ 0) (h : besselIC 0 w = 0) (k : ℕ) :
    besselIC k w = (lommel k).eval w⁻¹ * besselIC 1 w := by
  induction k using Nat.twoStepInduction with
  | zero => simpa [lommel] using h
  | one => simp [lommel]
  | more k ih ih1 =>
    have r := besselIC_recurrence ((k + 1 : ℕ) : ℤ) w
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring] at r
    have e : besselIC ((k + 2 : ℕ) : ℤ) w =
        besselIC k w - 2 * ((k : ℂ) + 1) * w⁻¹ * besselIC ((k + 1 : ℕ) : ℤ) w := by
      push_cast at r ⊢
      field_simp
      linear_combination -r
    rw [e, ih, ih1, lommel]
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    ring

lemma lommel_degree (k : ℕ) : (lommel k).natDegree ≤ k - 1 ∧ (lommel (k + 1)).natDegree ≤ k ∧
    (lommel (k + 1)).coeff k ≠ 0 := by
  induction k with
  | zero => simp [lommel]
  | succ k ih =>
    refine ⟨by simpa using ih.2.1, ?_, ?_⟩
    · rw [lommel]
      refine (natDegree_sub_le _ _).trans (max_le (ih.1.trans (by omega)) ?_)
      refine natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_C_mul_X_pow_le (2 * ((k : ℂ) + 1)) 1
      rw [pow_one] at this
      omega
    · rw [lommel, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul,
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 (by omega)), zero_sub, neg_ne_zero]
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) ih.2.2
      exact_mod_cast Nat.succ_ne_zero k

lemma lommel_independent (e : ℕ → ℂ) (N : ℕ)
    (h : ∑ k ∈ Finset.range N, C (e k) * lommel (k + 1) = 0) : ∀ k < N, e k = 0 := by
  induction N with
  | zero => exact fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ N ih =>
    have top : e N = 0 := by
      have c := congrArg (fun p : ℂ[X] => p.coeff N) h
      simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_zero] at c
      rw [Finset.sum_eq_zero, zero_add] at c
      · exact (mul_eq_zero.mp c).resolve_right (lommel_degree N).2.2
      · intro k hk
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (lommel_degree k).2.1
          (Finset.mem_range.mp hk)), mul_zero]
    rw [Finset.sum_range_succ, top, C_0, zero_mul, add_zero] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
    · exact ih h k h'
    · rw [h', top]

lemma sum_symm (N : ℕ) (g : ℤ → ℂ) : ∑ d ∈ Finset.Icc (-(N : ℤ)) N, g d =
    g 0 + ∑ k ∈ Finset.range N, (g ((k + 1 : ℕ) : ℤ) + g (-((k + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have s : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [s, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ]
    · ring
    · simp only [Finset.mem_Icc]
      omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

lemma pair_axis {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) {w : ℂ} (h : besselIC 0 w ≠ 0) :
    pair f (normSum N w) = moment f 0 + (∑ k ∈ Finset.range N,
      (moment f ((k + 1 : ℕ) : ℤ) + moment f (-((k + 1 : ℕ) : ℤ))) * besselIC ((k + 1 : ℕ) : ℤ) w) /
        besselIC 0 w := by
  rw [pair_normSum hf, sum_symm, Finset.sum_div]
  congr 1
  · rw [mode, div_self h, mul_one]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [mode, mode, besselIC_neg_order]
    ring

/-- On the positive imaginary axis with the zeros of `I_0` removed, and at a fixed cutoff `N`, the pairing
with a continuous `f` has a finite limit exactly when `c_d + c_{-d} = 0` for `1 ≤ d ≤ N`, where
`c_d = ∫ f(t) e^{idt} dt` over `[-π,π]`. -/
theorem axis_pairing_iff {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) :
    (∃ L : ℂ, Tendsto (fun x : ℝ => pair f (normSum N (Complex.I * x))) (regularAxis Complex.I)
      (𝓝 L)) ↔ ∀ k < N, moment f ((k + 1 : ℕ) : ℤ) + moment f (-((k + 1 : ℕ) : ℤ)) = 0 := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℂ, e = fun k : ℕ => moment f ((k + 1 : ℕ) : ℤ) +
    moment f (-((k + 1 : ℕ) : ℤ)) := ⟨_, rfl⟩
  constructor
  · rintro ⟨L, hL⟩
    have hb := hL.norm.eventually_le_const (lt_add_one ‖L‖)
    rw [regularAxis, eventually_inf_principal] at hb
    obtain ⟨R, hR⟩ := eventually_atTop.mp hb
    obtain ⟨A, hA⟩ : ∃ A : ℝ → ℂ, A = fun x : ℝ => ∑ k ∈ Finset.range N,
      e k * besselIC ((k + 1 : ℕ) : ℤ) (Complex.I * x) := ⟨_, rfl⟩
    have Ac : Continuous A := by
      rw [hA]
      exact continuous_finsetSum _ fun k _ => continuous_const.mul
        ((continuous_besselIC _).comp (by fun_prop))
    -- the numerator vanishes at every large zero of `I_0`
    have zero (a : ℝ) (ha : R < a) (hz : besselIC 0 (Complex.I * a) = 0)
        (hne : ∀ᶠ x : ℝ in 𝓝[≠] a, besselIC 0 (Complex.I * x) ≠ 0) : A a = 0 := by
      have b : ∀ᶠ x : ℝ in 𝓝[≠] a, ‖A x‖ ≤ (‖L‖ + 1 + ‖moment f 0‖) * ‖besselIC 0 (Complex.I * x)‖ := by
        filter_upwards [hne, nhdsWithin_le_nhds (lt_mem_nhds ha)] with x hx hxR
        have h1 := hR x hxR.le hx
        have h2 := pair_axis hf N hx
        have h3 : A x = (pair f (normSum N (Complex.I * x)) - moment f 0) *
            besselIC 0 (Complex.I * x) := by
          rw [h2, add_sub_cancel_left, div_mul_cancel₀ _ hx, hA, he]
        rw [h3, norm_mul]
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr)
      have t1 : Tendsto (fun x => ‖A x‖) (𝓝[≠] a) (𝓝 ‖A a‖) :=
        (Ac.norm.tendsto a).mono_left nhdsWithin_le_nhds
      have c2 : Continuous fun x : ℝ => (‖L‖ + 1 + ‖moment f 0‖) * ‖besselIC 0 (Complex.I * x)‖ :=
        continuous_const.mul ((continuous_besselIC 0).comp (by fun_prop)).norm
      have t2 := (c2.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
      rw [hz, norm_zero, mul_zero] at t2
      exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto t1 t2 b)
    -- a polynomial with infinitely many roots
    have p0 : ∑ k ∈ Finset.range N, C (e k) * lommel (k + 1) = 0 := by
      refine eq_zero_of_infinite_isRoot _ ?_
      obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = {a | max R 0 < a ∧ besselIC 0 (Complex.I * a) = 0 ∧
        besselIC 1 (Complex.I * a) ≠ 0 ∧ ∀ᶠ x : ℝ in 𝓝[≠] a, besselIC 0 (Complex.I * x) ≠ 0} := ⟨_, rfl⟩
      have Zi : Z.Infinite := by
        refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ => ?_
        obtain ⟨a, ha, _, _, h1, h2, _, h3⟩ := axis_poles (Or.inl rfl : Complex.I = Complex.I ∨ _)
          (max (max R 0) B)
        have : a ∈ Z := by
          rw [hZ]
          exact ⟨(le_max_left _ _).trans_lt ha, h1, h2, (h3 0).mono fun x hx => hx.1⟩
        exact absurd (hB this) (not_le.mpr ((le_max_right _ _).trans_lt ha))
      have inj : Set.InjOn (fun a : ℝ => (Complex.I * (a : ℂ))⁻¹) Z := by
        intro a _ b _ h
        have := mul_left_cancel₀ Complex.I_ne_zero (inv_injective h)
        exact_mod_cast this
      refine (Zi.image inj).mono ?_
      rintro _ ⟨a, ha, rfl⟩
      rw [hZ] at ha
      obtain ⟨h1, h2, h3, h4⟩ := ha
      have a0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ((le_max_right _ _).trans_lt h1).ne'
      have w0 := mul_ne_zero Complex.I_ne_zero a0
      have z := zero a ((le_max_left _ _).trans_lt h1) h2 h4
      rw [hA] at z
      simp only [lommel_eval w0 h2] at z
      simp only [mem_ofPred_eq, IsRoot.def, eval_finsetSum, eval_mul, eval_C]
      refine (mul_eq_zero.mp (Eq.trans ?_ z)).resolve_right h3
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    have := lommel_independent e N p0
    rw [he] at this
    exact this
  · intro h
    refine ⟨moment f 0, tendsto_const_nhds.congr' ?_⟩
    rw [regularAxis]
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with x hx
    rw [pair_axis hf N hx, Finset.sum_eq_zero, zero_div, add_zero]
    intro k hk
    rw [h k (Finset.mem_range.mp hk), zero_mul]

/-- In that case the pairing equals `∫ f` over `[-π,π]` at every argument with `I_0(w) ≠ 0`. -/
theorem axis_pairing_value {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ)
    (h : ∀ k < N, moment f ((k + 1 : ℕ) : ℤ) + moment f (-((k + 1 : ℕ) : ℤ)) = 0) {w : ℂ}
    (hw : besselIC 0 w ≠ 0) :
    pair f (normSum N w) = ∫ t in (-Real.pi)..Real.pi, f t := by
  rw [pair_axis hf N hw, Finset.sum_eq_zero, zero_div, add_zero]
  · simp [moment]
  · intro k hk
    rw [h k (Finset.mem_range.mp hk), zero_mul]

end Axis


def ratio_large_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.ratio_large"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ratio_limit_one_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.ratio_limit_one"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def odd_ratio_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.odd_ratio_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def even_ratio_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.even_ratio_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def even_ratio_sufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.even_ratio_sufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def even_ratio_necessary_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.even_ratio_necessary"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def power_odd_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.power_odd"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def power_even_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-04"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.power_even"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1219
    lineEnd := 1224
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def plus_bound_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.plus_bound"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def scaled_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.scaled_tendsto"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def scaled_large_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.scaled_large"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def scaled_lower_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-02"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.scaled_lower"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1532
    lineEnd := 1535
    latexLabel := some "eq:In_asymp"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pair_bound_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.pair_bound"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pairing_joint_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.pairing_joint"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pairing_iterated_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.pairing_iterated"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def first_mode_fails_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.first_mode_fails"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pairing_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.pairing_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def modeBound_path_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.modeBound_path"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def modeBound_diverges_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.modeBound_diverges"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def axis_pairing_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.axis_pairing_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def axis_pairing_value_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_130.axis_pairing_value"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_130
