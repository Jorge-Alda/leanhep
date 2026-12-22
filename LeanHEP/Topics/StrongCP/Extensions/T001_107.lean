/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import LeanHEP.Topics.StrongCP.Audits.ANOM_001_17
import LeanHEP.Topics.StrongCP.Extensions.T001_102

/-!
# The periodic delta in the multi-flavour partition function (`T001-107`)

`Ai:2020ptm#EQ-07` (arXiv:2001.07152v5, `CPlimits.tex` L1441-1451), following `ANOM-001-17`.

## Setting

`rawSum N w t = ∑_{|d| ≤ N} e^{idt} I_d(w)` and `normSum N w t = rawSum N w t / I_0(w)`, with
`I_d = besselIC d` the integer-order modified Bessel function of `T001_97`. In the paper
`w = 2iκ_{N_f}VT` and `t = ᾱ + θ + N_f π`. The volume is taken to infinity along
`w = ray φ R = R e^{iφ}`, `R → +∞`, with `φ` fixed. `pair f g = ∫_{-π}^{π} f(t) g(t) dt`.
Test functions `f : ℝ → ℂ` are `2π`-periodic and `C¹`, which includes the smooth ones.

## Results

1. *Open right half-plane*, `|φ| < π/2` (real argument is `φ = 0`). `pair f (normSum N w)` tends to
   `2π f(0)` jointly in `(N, R)` with no relation between them (`joint_limit`), and in both iterated
   orders (`volume_first`, `sum_first`). At fixed `N` the volume limit is the pairing with
   `phaseWindowSum` (`volume_limit`), and at fixed `w` the cutoff limit is the pairing with
   `e^{w cos t}/I_0(w)` (`cutoff_limit`). Both of these hold for continuous `f`. The joint limit
   uses the bound `|I_d(w)/I_0(w)| ≤ I_0(Re w)/|I_0(w)| → 1/√(cos φ)`, uniform in `d`.
2. *Open left half-plane*, `π/2 < |φ| ≤ π`. The same three limits exist and equal `2π f(π)`.
3. *Imaginary axis.* For `f(t) = e^{-it}` the pairing at any cutoff `N ≥ 1` equals
   `2π I_1(w)/I_0(w)` and has no finite limit along `w = ±ix`, `x → +∞` (`imaginary_axis_no_limit`). At
   zeros of `I_0` the quotient has Lean's value `0`.
4. *No normalization.* For `f = 1` the pairing with `rawSum` is `2π I_0(w)` at every cutoff
   (`pair_one_rawSum`), and `|I_0(w)| → ∞` for `|φ| < π/2`. In that range the pairing of `rawSum`
   with `f` is unbounded in the joint limit whenever `f(0) ≠ 0` (`raw_unbounded`).
5. *Pointwise.* For `|φ| < π/2` and every `t`, `normSum` has no finite limit volume first or jointly.
   With all sectors summed first the density `e^{w cos t}/I_0(w)` tends to `0` if `cos t < 1`, and
   its modulus tends to infinity if `cos t = 1`.
6. *Paper variables.* `partition` is the truncated sum of the sectors
   `I_{Δn}(2z) (-1)^{N_f Δn} e^{iΔn(ᾱ+θ)}`. For `z = iκx e^{-iε}` with `κ > 0`, `0 < ε < π`, and for
   `z = κx`, its pairing in `θ`, divided by `I_0(2z)`, tends to `2π f(-(ᾱ + N_f π))` as `N` and `x` tend
   to infinity, jointly and in both iterated orders. For `z = iκx e^{+iε}` the three limits are
   `2π f(π - (ᾱ + N_f π))`.

These statements concern the partition function alone. A ratio of two sector sums is not covered,
and no statement about an observable is made. Test functions that are only continuous are not
treated for the limits `2π f(0)` and `2π f(π)`.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_107

noncomputable section

open Filter Topology MeasureTheory
open LeanHEP LeanHEP.Topics.StrongCP.PhaseFactorizedSectorModel
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_97 LeanHEP.Topics.StrongCP.Extensions.T001_102

/-! ## Ratios of Bessel functions on a ray -/

/-- `I_d(w) / I_0(w)`. -/
def mode (d : ℤ) (w : ℂ) : ℂ := besselIC d w / besselIC 0 w

/-- `I_0(Re w) / |I_0(w)|`, a bound for every `|I_d(w)/I_0(w)|`. -/
def modeBound (w : ℂ) : ℝ := ‖besselIC 0 (w.re : ℂ)‖ / ‖besselIC 0 w‖

/-- `|I_d(w)| ≤ I_0(Re w)`. -/
lemma norm_besselIC_le (d : ℤ) (w : ℂ) : ‖besselIC d w‖ ≤ ‖besselIC 0 (w.re : ℂ)‖ := by
  have h0 : besselIC 0 (w.re : ℂ) =
      ((Real.pi⁻¹ * ∫ t in (0 : ℝ)..Real.pi, Real.exp (w.re * Real.cos t) : ℝ) : ℂ) := by
    unfold besselIC
    push_cast
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..Real.pi, Real.exp (w.re * Real.cos t) :=
    intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ => (Real.exp_pos _).le
  rw [h0, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (by positivity) hnn)]
  unfold besselIC
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.norm_integral_le_of_norm_le Real.pi_pos.le ?_ ?_
  · refine Eventually.of_forall fun t _ => ?_
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    have : (w * (Real.cos t : ℂ)).re = w.re * Real.cos t := by
      rw [mul_comm, Complex.re_ofReal_mul, mul_comm]
    rw [this]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  · exact (by fun_prop : Continuous fun t : ℝ => Real.exp (w.re * Real.cos t)).intervalIntegrable _ _

lemma norm_mode_le (d : ℤ) (w : ℂ) : ‖mode d w‖ ≤ modeBound w := by
  unfold mode modeBound
  rw [norm_div]
  exact div_le_div_of_nonneg_right (norm_besselIC_le d w) (norm_nonneg _)

/-- On the ray at angle `|φ| < π/2` the uniform bound tends to `1/√(cos φ)`. -/
theorem modeBound_tendsto {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    Tendsto (fun R : ℝ => modeBound (ray φ R)) atTop (𝓝 (1 / Real.sqrt (Real.cos φ))) := by
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hφ).1], (abs_lt.mp hφ).2⟩
  have h1 := (besselIC_asymp_ray hφ 0).norm
  have h2 := ((besselIC_asymp_ray (φ := 0) (by simpa using Real.pi_div_two_pos) 0).comp
    (tendsto_id.atTop_mul_const hc)).norm
  have hg : ∀ {ψ : ℝ}, |ψ| < Real.pi / 2 → ‖gaussRay ψ‖ = Real.sqrt (Real.pi / 2) := by
    intro ψ hψ
    rw [gaussRay_eq hψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp]
    simp
  rw [hg hφ] at h1
  rw [hg (by simpa using Real.pi_div_two_pos)] at h2
  have hs : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 := (h2.div h1 hs).mul_const (1 / Real.sqrt (Real.cos φ))
  rw [div_self hs, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have hr : ((R * Real.cos φ : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) =
      ((ray φ R).re : ℂ) := by rw [ray_re]; simp
  simp only [Pi.div_apply, Function.comp_apply, id_eq]
  rw [hr]
  change _ = ‖besselIC 0 ((ray φ R).re : ℂ)‖ / ‖besselIC 0 (ray φ R)‖
  have e1 : ‖Complex.exp (-((R * Real.cos φ : ℝ) : ℂ) * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)))‖ =
      Real.exp (-(R * Real.cos φ)) := by
    rw [Complex.norm_exp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_neg,
      Complex.ofReal_re]
  have e2 : ‖Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ))‖ = Real.exp (-(R * Real.cos φ)) := by
    rw [Complex.norm_exp, show -(R : ℂ) * Complex.exp (Complex.I * φ) = -ray φ R by unfold ray; ring,
      Complex.neg_re, ray_re]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, e1, e2, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sqrt_mul hR.le]
  change _ * ‖besselIC 0 ((ray φ R).re : ℂ)‖ / (_ * ‖besselIC 0 (ray φ R)‖) * _ = _
  have a1 := (Real.sqrt_pos.mpr hR).ne'
  have a2 := (Real.sqrt_pos.mpr hc).ne'
  have a3 : ‖Real.pi‖ ≠ 0 := norm_ne_zero_iff.mpr Real.pi_ne_zero
  have a4 := (Real.exp_pos (-(R * Real.cos φ))).ne'
  by_cases hz : ‖besselIC 0 (ray φ R)‖ = 0
  · simp [hz]
  · field_simp

/-- If `∑ |a_d| < ∞`, `m_i(d) → r(d)` for each `d` and `|m_i(d)| ≤ C` eventually for all `d`, then
`∑_{|d| ≤ N} a_d m_i(d) → ∑_d a_d r(d)` jointly in `(N, i)`. -/
theorem joint_core {ι : Type*} {l : Filter ι} {a r : ℤ → ℂ} {m : ι → ℤ → ℂ} {C : ℝ}
    (ha : Summable fun d => ‖a d‖) (hm : ∀ d, Tendsto (fun i => m i d) l (𝓝 (r d)))
    (hb : ∀ᶠ i in l, ∀ d, ‖m i d‖ ≤ C) :
    Tendsto (fun p : ℕ × ι => ∑ d ∈ Finset.Icc (-(p.1 : ℤ)) p.1, a d * m p.2 d)
      (atTop ×ˢ l) (𝓝 (∑' d, a d * r d)) := by
  have hN : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) N) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun a b h => Finset.Icc_subset_Icc (by omega) (by omega)) fun d => ⟨d.natAbs, ?_⟩
    simp only [Finset.mem_Icc]; omega
  have key : Tendsto (fun p : ℕ × ι => ∑' d, (if d ∈ Finset.Icc (-(p.1 : ℤ)) p.1 then a d * m p.2 d else 0))
      (atTop ×ˢ l) (𝓝 (∑' d, a d * r d)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun d => ‖a d‖ * C) (ha.mul_right C) ?_ ?_
    · intro d
      have h1 : ∀ᶠ p : ℕ × ι in atTop ×ˢ l, d ∈ Finset.Icc (-(p.1 : ℤ)) p.1 :=
        ((tendsto_fst (f := (atTop : Filter ℕ)) (g := l)).eventually
          (eventually_ge_atTop d.natAbs)).mono fun p hp => by
            have : d.natAbs ≤ p.1 := hp
            simp only [Finset.mem_Icc]; omega
      refine (((hm d).comp tendsto_snd).const_mul (a d)).congr' ?_
      filter_upwards [h1] with p hp
      simp only [Function.comp_apply]; rw [ite_eq_left hp]
    · filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ)) (g := l)).eventually hb] with p hp d
      split_ifs
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hp d) (norm_nonneg _)
      · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hp d))
  refine key.congr fun p => ?_
  rw [tsum_eq_sum (s := Finset.Icc (-(p.1 : ℤ)) p.1) (fun d hd => ite_eq_right hd)]
  exact Finset.sum_congr rfl fun d hd => ite_eq_left hd
/-! ## Fourier moments of a test function -/

/-- `∫_{-π}^{π} f(t) e^{idt} dt`. -/
def moment (f : ℝ → ℂ) (d : ℤ) : ℂ :=
  ∫ t in (-Real.pi)..Real.pi, f t * Complex.exp (Complex.I * d * t)

local instance : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

lemma fourier_eq (n : ℤ) (t : ℝ) :
    (fourier n (t : AddCircle (2 * Real.pi)) : ℂ) = Complex.exp (Complex.I * n * t) := by
  rw [fourier_coe_apply]
  congr 1
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

lemma coeff_eq_moment {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi)) (d : ℤ) :
    fourierCoeff (T := 2 * Real.pi) hp.lift (-d) = (2 * Real.pi : ℂ)⁻¹ * moment f d := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi), show -Real.pi + 2 * Real.pi = Real.pi by ring]
  unfold moment
  rw [Complex.real_smul]
  push_cast
  rw [one_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [neg_neg, Function.Periodic.lift_coe, smul_eq_mul]
  rw [fourier_eq, mul_comm]

lemma moment_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) (d : ℤ) :
    moment (deriv f) d = -(Complex.I * d) * moment f d := by
  unfold moment
  have hd : ∀ t : ℝ, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by norm_num) t).hasDerivAt
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * d * t))
      (Complex.I * d * Complex.exp (Complex.I * d * t)) t := by
    intro t
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * d)).cexp.comp_ofReal
    simpa [mul_comm] using h
  have hc : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  have h := intervalIntegral.integral_deriv_mul_eq_sub (a := -Real.pi) (b := Real.pi)
    (u := f) (v := fun t : ℝ => Complex.exp (Complex.I * d * t)) (fun t _ => hd t) (fun t _ => he t)
    (hc.intervalIntegrable _ _) ((by fun_prop : Continuous fun t : ℝ =>
      Complex.I * d * Complex.exp (Complex.I * d * t)).intervalIntegrable _ _)
  have hb : f Real.pi * Complex.exp (Complex.I * d * (Real.pi : ℝ)) -
      f (-Real.pi) * Complex.exp (Complex.I * d * ((-Real.pi : ℝ) : ℂ)) = 0 := by
    have h1 : f Real.pi = f (-Real.pi) := by rw [← hp (-Real.pi)]; congr 1; ring
    have h2 : Complex.exp (Complex.I * d * (Real.pi : ℝ)) =
        Complex.exp (Complex.I * d * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨d, by push_cast; ring⟩
    rw [h1, h2, sub_self]
  rw [hb] at h
  have hfc := hf.continuous
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun t : ℝ => deriv f t * Complex.exp (Complex.I * d * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun t : ℝ => f t * (Complex.I * d * Complex.exp (Complex.I * d * t))).intervalIntegrable _ _)] at h
  have h3 : ∫ t in (-Real.pi)..Real.pi, f t * (Complex.I * d * Complex.exp (Complex.I * d * t)) =
      Complex.I * d * ∫ t in (-Real.pi)..Real.pi, f t * Complex.exp (Complex.I * d * t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [h3] at h
  linear_combination h

lemma summable_sq_moment {g : ℝ → ℂ} (hg : Continuous g) :
    Summable fun d : ℤ => ‖moment g d‖ ^ 2 := by
  have hab : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have hL : MemLp g 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -Real.pi) (b := Real.pi)).exists_bound_of_continuousOn
      hg.continuousOn
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    exact hC t (Set.Ioc_subset_Icc_self ht)
  have h := (hasSum_sq_fourierCoeffOn hab hL).summable
  have hc : ∀ n : ℤ, moment g (-n) = (2 * Real.pi : ℂ) * fourierCoeffOn hab g n := by
    intro n
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [fourierCoeffOn_eq_integral, Complex.real_smul, ← mul_assoc]
    have e : (2 * Real.pi : ℂ) * ((1 / (Real.pi - -Real.pi) : ℝ) : ℂ) = 1 := by
      push_cast; field_simp; ring
    rw [e, one_mul]
    unfold moment
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [smul_eq_mul]
    rw [fourier_coe_apply, mul_comm]
    congr 2
    push_cast
    field_simp
    ring
  have h2 : Summable fun n : ℤ => ‖moment g (-n)‖ ^ 2 := by
    refine (h.mul_left (‖(2 * Real.pi : ℂ)‖ ^ 2)).congr fun n => ?_
    rw [hc, norm_mul (2 * Real.pi : ℂ) (fourierCoeffOn hab g n), mul_pow]
  exact (Equiv.neg ℤ).summable_iff.mp h2

/-- The moments of a `C¹` periodic function are absolutely summable. -/
theorem summable_moment {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    Summable fun d : ℤ => ‖moment f d‖ := by
  have h1 := summable_sq_moment (hf.continuous_deriv (by norm_num))
  have h2 : Summable fun d : ℤ => 1 / (d : ℝ) ^ 2 := Real.summable_one_div_int_pow.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually (g := fun d : ℤ => ‖moment (deriv f) d‖ ^ 2 + 1 / (d : ℝ) ^ 2) (h1.add h2) ?_
  refine (Set.finite_singleton (0 : ℤ)).subset fun d hd => ?_
  by_contra h0
  apply hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast h0
  have hpos : 0 < |(d : ℝ)| := abs_pos.mpr hd0
  have hn : ‖moment (deriv f) d‖ = |(d : ℝ)| * ‖moment f d‖ := by
    rw [moment_deriv hf hp, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have h3 : ‖moment f d‖ = ‖moment (deriv f) d‖ * (1 / |(d : ℝ)|) := by rw [hn]; field_simp
  change ‖‖moment f d‖‖ ≤ _
  rw [norm_norm, h3, ← sq_abs (d : ℝ), show 1 / |(d : ℝ)| ^ 2 = (1 / |(d : ℝ)|) ^ 2 by ring]
  nlinarith [sq_nonneg (‖moment (deriv f) d‖ - 1 / |(d : ℝ)|), sq_nonneg (‖moment (deriv f) d‖), sq_nonneg (1 / |(d : ℝ)|)]

/-- Fourier inversion at `x` for a `C¹` periodic function. -/
theorem hasSum_moment {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    HasSum (fun d : ℤ => moment f d * Complex.exp (-(Complex.I * d * x))) (2 * Real.pi * f x) := by
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨hp.lift, by
    refine continuous_coinduced_dom.mpr ?_
    exact hf.continuous⟩
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hs : Summable (fourierCoeff F) := by
    have h := ((summable_moment hf hp).of_norm.mul_left ((2 * Real.pi : ℂ)⁻¹))
    have h' : Summable fun d : ℤ => fourierCoeff F (-d) := h.congr fun d => (coeff_eq_moment hp d).symm
    exact (Equiv.neg ℤ).summable_iff.mp h'
  have h := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (2 * Real.pi))
  have h2 := ((Equiv.neg ℤ).hasSum_iff.mpr h).mul_left (2 * Real.pi : ℂ)
  have hF : F (x : AddCircle (2 * Real.pi)) = f x := rfl
  rw [hF] at h2
  convert h2 using 1
  funext d
  have h3 : fourierCoeff F (-d) = (2 * Real.pi : ℂ)⁻¹ * moment f d := coeff_eq_moment hp d
  simp only [Function.comp_apply, Equiv.neg_apply, smul_eq_mul]
  rw [h3, fourier_eq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpi, one_mul]
  congr 2
  push_cast; ring

/-! ## Truncated sector sum and its pairing with a test function -/

attribute [local irreducible] besselIC

/-- `∑_{|d| ≤ N} e^{idt} I_d(w)`. -/
def rawSum (N : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * d * t) * besselIC d w

/-- `rawSum` divided by its zeroth mode `I_0(w)`. -/
def normSum (N : ℕ) (w : ℂ) (t : ℝ) : ℂ := rawSum N w t / besselIC 0 w

/-- `∫_{-π}^{π} f(t) g(t) dt`. -/
def pair (f g : ℝ → ℂ) : ℂ := ∫ t in (-Real.pi)..Real.pi, f t * g t

lemma pair_rawSum {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) (w : ℂ) :
    pair f (rawSum N w) = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * besselIC d w := by
  unfold pair rawSum moment
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun (d : ℤ) _ => (by fun_prop : Continuous fun t : ℝ =>
    f t * (Complex.exp (Complex.I * d * t) * besselIC d w)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun t _ => by ring

lemma pair_normSum_eq_div (f : ℝ → ℂ) (N : ℕ) (w : ℂ) :
    pair f (normSum N w) = pair f (rawSum N w) / besselIC 0 w := by
  unfold pair normSum
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun t _ => by ring

lemma pair_normSum {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) (w : ℂ) :
    pair f (normSum N w) = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * mode d w := by
  rw [pair_normSum_eq_div, pair_rawSum hf, Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by unfold mode; ring

/-! ## Mode limits -/

lemma mode_tendsto {φ : ℝ} (hφ : |φ| < Real.pi / 2) (d : ℤ) :
    Tendsto (fun R : ℝ => mode d (ray φ R)) atTop (𝓝 1) := by
  simpa [mode, ray] using (besselIC_ratio_tendsto_one hφ 0 d).2

lemma besselIC_zero_ne {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    ∀ᶠ R : ℝ in atTop, besselIC 0 (ray φ R) ≠ 0 := (besselIC_ratio_tendsto_one hφ 0 0).1

lemma mode_neg (d : ℤ) (w : ℂ) : mode d (-w) = (-1 : ℂ) ^ d.natAbs * mode d w := by
  unfold mode
  rw [besselIC_neg_arg, besselIC_neg_arg]
  simp [mul_div_assoc]

lemma modeBound_eventually {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    ∀ᶠ R : ℝ in atTop, ∀ d : ℤ, ‖mode d (ray φ R)‖ ≤ 1 / Real.sqrt (Real.cos φ) + 1 := by
  filter_upwards [(modeBound_tendsto hφ).eventually (eventually_le_nhds (lt_add_one _))] with R hR d
  exact (norm_mode_le d _).trans hR

lemma hasSum_moment_zero {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) : HasSum (moment f) (2 * Real.pi * f 0) := by
  simpa using hasSum_moment hf hp 0

lemma hasSum_moment_pi {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    HasSum (fun d : ℤ => moment f d * (-1 : ℂ) ^ d.natAbs) (2 * Real.pi * f Real.pi) := by
  convert hasSum_moment hf hp Real.pi using 1
  funext d
  congr 1
  rw [show -(Complex.I * (d : ℂ) * (Real.pi : ℝ)) = ((-d : ℤ) : ℂ) * (Real.pi * Complex.I) by
    push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rcases Int.natAbs_eq d with h | h
  · conv_rhs => rw [h, zpow_neg, zpow_natCast]
    rcases neg_one_pow_eq_or ℂ d.natAbs with h2 | h2 <;> rw [h2] <;> norm_num
  · conv_rhs => rw [h, neg_neg, zpow_natCast]

/-! ## Open right half-plane -/

/-- For `|φ| < π/2` and `C¹` periodic `f`, the pairing tends to `2π f(0)` as `(N, R) → (∞, ∞)`, with
no relation between `N` and `R`. -/
theorem joint_limit {φ : ℝ} (hφ : |φ| < Real.pi / 2) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    Tendsto (fun p : ℕ × ℝ => pair f (normSum p.1 (ray φ p.2))) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f 0)) := by
  have h := joint_core (summable_moment hf hp) (mode_tendsto hφ) (modeBound_eventually hφ)
  simp only [mul_one, (hasSum_moment_zero hf hp).tsum_eq] at h
  exact h.congr fun p => (pair_normSum hf.continuous _ _).symm

lemma pair_window {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) :
    pair f (fun t => phaseWindowSum t N) = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d := by
  unfold pair phaseWindowSum sectorWindow moment
  simp_rw [Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum fun (d : ℤ) _ => (by fun_prop : Continuous fun t : ℝ =>
    f t * Complex.exp (Complex.I * d * t)).intervalIntegrable _ _

/-- Volume limit at fixed cutoff, for continuous `f`. -/
theorem volume_limit {φ : ℝ} (hφ : |φ| < Real.pi / 2) {f : ℝ → ℂ} (hf : Continuous f) (N : ℕ) :
    Tendsto (fun R : ℝ => pair f (normSum N (ray φ R))) atTop (𝓝 (pair f (fun t => phaseWindowSum t N))) := by
  have h : Tendsto (fun R : ℝ => ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * mode d (ray φ R))
      atTop (𝓝 (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * 1)) :=
    tendsto_finsetSum _ fun d _ => (mode_tendsto hφ d).const_mul _
  simp only [mul_one, ← pair_window hf] at h
  exact h.congr fun R => (pair_normSum hf _ _).symm

lemma tendsto_Icc_sum {a : ℤ → ℂ} {L : ℂ} (h : HasSum a L) :
    Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a d) atTop (𝓝 L) := by
  refine h.comp (tendsto_atTop_finset_of_monotone
    (fun a b h => Finset.Icc_subset_Icc (by omega) (by omega)) fun d => ⟨d.natAbs, ?_⟩)
  simp only [Finset.mem_Icc]; omega

/-- All sectors summed: `∑_d e^{idt} I_d(w) = e^{w cos t}`. -/
theorem rawSum_tendsto (w : ℂ) (t : ℝ) :
    Tendsto (fun N : ℕ => rawSum N w t) atTop (𝓝 (Complex.exp (w * Real.cos t))) := by
  have h := hasSum_genFun (w / 2) (Complex.exp_ne_zero (Complex.I * t))
  rw [show 2 * (w / 2) = w by ring, show w / 2 * (Complex.exp (Complex.I * t) +
    (Complex.exp (Complex.I * t))⁻¹) = w * Real.cos t by
      rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
      rw [show (t : ℂ) * Complex.I = Complex.I * t by ring, show -(t : ℂ) * Complex.I = -(Complex.I * t) by ring]
      ring] at h
  refine (tendsto_Icc_sum h).congr fun N => Finset.sum_congr rfl fun d _ => ?_
  rw [← Complex.exp_intCast_mul]; congr 2; ring

lemma summable_besselIC (w : ℂ) : Summable fun d : ℤ => ‖besselIC d w‖ := by
  have h := (hasSum_genFun (w / 2) one_ne_zero).summable
  simp only [one_zpow, one_mul, show 2 * (w / 2) = w by ring] at h
  exact h.norm

lemma norm_rawSum_le (N : ℕ) (w : ℂ) (t : ℝ) : ‖rawSum N w t‖ ≤ ∑' d : ℤ, ‖besselIC d w‖ := by
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ d : ℤ, ‖Complex.exp (Complex.I * d * t) * besselIC d w‖ = ‖besselIC d w‖ := by
    intro d
    rw [norm_mul, show Complex.I * (d : ℂ) * t = ((d * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [h]
  exact (summable_besselIC w).sum_le_tsum _ fun d _ => norm_nonneg _

/-- Cutoff limit at fixed `w`, for continuous `f`. If `I_0(w) = 0` both sides are zero by Lean's
division convention. -/
theorem cutoff_limit {f : ℝ → ℂ} (hf : Continuous f) (w : ℂ) :
    Tendsto (fun N : ℕ => pair f (normSum N w)) atTop
      (𝓝 (pair f (fun t => Complex.exp (w * Real.cos t) / besselIC 0 w))) := by
  unfold pair
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => ‖f t‖ * ((∑' d : ℤ, ‖besselIC d w‖) / ‖besselIC 0 w‖)) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun N => Continuous.aestronglyMeasurable ?_
    unfold normSum rawSum
    fun_prop
  · refine Eventually.of_forall fun N => Eventually.of_forall fun t _ => ?_
    rw [norm_mul, normSum, norm_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (norm_rawSum_le N w t) (norm_nonneg _)) (norm_nonneg _)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      ‖f t‖ * ((∑' d : ℤ, ‖besselIC d w‖) / ‖besselIC 0 w‖)).intervalIntegrable _ _
  · exact Eventually.of_forall fun t _ => ((rawSum_tendsto w t).div_const _).const_mul _

/-- Volume first, then cutoff. -/
theorem volume_first {φ : ℝ} (hφ : |φ| < Real.pi / 2) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    IteratedLimit (fun (N : ℕ) (R : ℝ) => pair f (normSum N (ray φ R))) atTop atTop
      (2 * Real.pi * f 0) := by
  refine ⟨fun N => pair f (fun t => phaseWindowSum t N),
    Eventually.of_forall fun N => volume_limit hφ hf.continuous N, ?_⟩
  exact (tendsto_Icc_sum (hasSum_moment_zero hf hp)).congr fun N =>
    (pair_window hf.continuous N).symm

/-- A joint limit whose inner limits exist gives the iterated limit. -/
lemma iterated_of_joint {F : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {L : ℂ}
    (h : Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ atTop) (𝓝 L))
    (hG : ∀ R, Tendsto (fun N => F N R) atTop (𝓝 (G R))) : Tendsto G atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.mp h (ε / 2) (by linarith))
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.mp h1
  filter_upwards [hpb] with R hR
  have h2 : ∀ᶠ N in atTop, dist (F N R) L ≤ ε / 2 := hpa.mono fun N hN => (hab hN hR).le
  have h3 : dist (G R) L ≤ ε / 2 := le_of_tendsto ((hG R).dist tendsto_const_nhds) h2
  linarith

/-- Cutoff first, then volume. -/
theorem sum_first {φ : ℝ} (hφ : |φ| < Real.pi / 2) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    IteratedLimit (fun (R : ℝ) (N : ℕ) => pair f (normSum N (ray φ R))) atTop atTop
      (2 * Real.pi * f 0) :=
  ⟨_, Eventually.of_forall fun R => cutoff_limit hf.continuous (ray φ R),
    iterated_of_joint (joint_limit hφ hf hp) fun R => cutoff_limit hf.continuous (ray φ R)⟩

/-! ## Left half-plane -/

/-- A ray in the left half-plane is minus a ray in the right half-plane. -/
lemma exists_reflected {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi) :
    ∃ ψ : ℝ, |ψ| < Real.pi / 2 ∧ ∀ R, ray φ R = -ray ψ R := by
  rcases le_or_gt 0 φ with h | h
  · refine ⟨φ - Real.pi, ?_, fun R => ?_⟩
    · rw [abs_of_nonneg h] at hφ1 hφ2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · unfold ray
      rw [show Complex.I * ((φ - Real.pi : ℝ) : ℂ) = Complex.I * φ - Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  · refine ⟨φ + Real.pi, ?_, fun R => ?_⟩
    · rw [abs_of_neg h] at hφ1 hφ2; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · unfold ray
      rw [show Complex.I * ((φ + Real.pi : ℝ) : ℂ) = Complex.I * φ + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring

/-- For `π/2 < |φ| ≤ π` the joint limit is `2π f(π)`. -/
theorem joint_limit_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    Tendsto (fun p : ℕ × ℝ => pair f (normSum p.1 (ray φ p.2))) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f Real.pi)) := by
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  have h := joint_core (m := fun R d => mode d (ray φ R)) (r := fun d => (-1 : ℂ) ^ d.natAbs)
    (C := 1 / Real.sqrt (Real.cos ψ) + 1) (l := (atTop : Filter ℝ)) (summable_moment hf hp) (fun d => by
      simp only [hneg, mode_neg]
      simpa using (mode_tendsto hψ d).const_mul ((-1 : ℂ) ^ d.natAbs)) (by
      filter_upwards [modeBound_eventually hψ] with R hR d
      rw [hneg, mode_neg, norm_mul]
      simpa using hR d)
  rw [(hasSum_moment_pi hf hp).tsum_eq] at h
  exact h.congr fun p => (pair_normSum hf.continuous _ _).symm

/-- For `π/2 < |φ| ≤ π` both iterated limits equal `2π f(π)`. -/
theorem iterated_limits_left {φ : ℝ} (hφ1 : Real.pi / 2 < |φ|) (hφ2 : |φ| ≤ Real.pi) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    IteratedLimit (fun (N : ℕ) (R : ℝ) => pair f (normSum N (ray φ R))) atTop atTop
      (2 * Real.pi * f Real.pi) ∧
    IteratedLimit (fun (R : ℝ) (N : ℕ) => pair f (normSum N (ray φ R))) atTop atTop
      (2 * Real.pi * f Real.pi) := by
  refine ⟨⟨fun N => ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * (-1 : ℂ) ^ d.natAbs,
    Eventually.of_forall fun N => ?_, tendsto_Icc_sum (hasSum_moment_pi hf hp)⟩,
    ⟨_, Eventually.of_forall fun R => cutoff_limit hf.continuous (ray φ R),
      iterated_of_joint (joint_limit_left hφ1 hφ2 hf hp)
        fun R => cutoff_limit hf.continuous (ray φ R)⟩⟩
  obtain ⟨ψ, hψ, hneg⟩ := exists_reflected hφ1 hφ2
  have h : Tendsto (fun R : ℝ => ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * mode d (ray φ R))
      atTop (𝓝 (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), moment f d * (-1 : ℂ) ^ d.natAbs)) := by
    refine tendsto_finsetSum _ fun d _ => Tendsto.const_mul _ ?_
    simp only [hneg, mode_neg]
    simpa using (mode_tendsto hψ d).const_mul ((-1 : ℂ) ^ d.natAbs)
  exact h.congr fun R => (pair_normSum hf.continuous _ _).symm

/-! ## Imaginary axis -/

lemma moment_exp (k d : ℤ) :
    moment (fun t => Complex.exp (-(Complex.I * k * t))) d = if d = k then (2 * Real.pi : ℂ) else 0 := by
  unfold moment
  simp_rw [← Complex.exp_add]
  split_ifs with h
  · subst h
    simp_rw [neg_add_cancel, Complex.exp_zero]
    rw [intervalIntegral.integral_const, Complex.real_smul]; push_cast; ring
  · have hd : (Complex.I * ((d - k : ℤ) : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast sub_ne_zero.mpr h)
    have : ∀ t : ℝ, -(Complex.I * (k : ℂ) * t) + Complex.I * (d : ℂ) * t =
        Complex.I * ((d - k : ℤ) : ℂ) * t := fun t => by push_cast; ring
    simp_rw [this]
    rw [integral_exp_mul_complex hd]
    have e : Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * (Real.pi : ℝ)) =
        Complex.exp (Complex.I * ((d - k : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨d - k, by push_cast; ring⟩
    rw [e, sub_self, zero_div]

/-- The test function `e^{-ikt}` picks out one mode at every cutoff `N ≥ |k|`. -/
lemma pair_exp_rawSum {N : ℕ} {k : ℤ} (hN : k.natAbs ≤ N) (w : ℂ) :
    pair (fun t => Complex.exp (-(Complex.I * k * t))) (rawSum N w) = 2 * Real.pi * besselIC k w := by
  rw [pair_rawSum (by fun_prop)]
  simp_rw [moment_exp, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ k, ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

lemma pair_exp_normSum {N : ℕ} {k : ℤ} (hN : k.natAbs ≤ N) (w : ℂ) :
    pair (fun t => Complex.exp (-(Complex.I * k * t))) (normSum N w) = 2 * Real.pi * mode k w := by
  rw [pair_normSum_eq_div, pair_exp_rawSum hN, mode, mul_div_assoc]

/-- On the imaginary axis the normalized first mode has no finite limit, at every fixed cutoff `N ≥ 1`. -/
theorem imaginary_axis_no_limit {N : ℕ} (hN : 1 ≤ N) {σ : ℂ} (hσ : σ = Complex.I ∨ σ = -Complex.I) :
    ¬ ∃ L : ℂ, Tendsto (fun x : ℝ =>
      pair (fun t => Complex.exp (-(Complex.I * (1 : ℤ) * t))) (normSum N (σ * x))) atTop (𝓝 L) := by
  rintro ⟨L, h⟩
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h' : Tendsto (fun x : ℝ => mode 1 (σ * x)) atTop (𝓝 ((2 * Real.pi : ℂ)⁻¹ * L)) := by
    refine (h.const_mul ((2 * Real.pi : ℂ)⁻¹)).congr fun x => ?_
    rw [pair_exp_normSum (by simpa using hN), ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have hs := besselIC_ratio_stokes_no_limit 0 (s := 1) (Or.inl rfl)
  rcases hσ with rfl | rfl
  · exact hs.1 ⟨_, by simpa [mode] using h'⟩
  · exact hs.2.2 ⟨_, by simpa [mode] using h'⟩

/-! ## Raw sum -/

/-- `√R e^{-R cos φ} |I₀(R e^{iφ})| → √(π/2)/π` for `|φ| < π/2`. -/
lemma norm_zero_asymp {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    Tendsto (fun R : ℝ => Real.sqrt R * Real.exp (-(R * Real.cos φ)) * ‖besselIC 0 (ray φ R)‖) atTop
      (𝓝 (Real.sqrt (Real.pi / 2) / Real.pi)) := by
  have h := (besselIC_asymp_ray hφ 0).norm.div_const Real.pi
  have hg : ‖gaussRay φ‖ = Real.sqrt (Real.pi / 2) := by
    rw [gaussRay_eq hφ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp]
    simp
  rw [hg] at h
  refine h.congr fun R => ?_
  have e2 : ‖Complex.exp (-(R : ℂ) * Complex.exp (Complex.I * φ))‖ = Real.exp (-(R * Real.cos φ)) := by
    rw [Complex.norm_exp, show -(R : ℂ) * Complex.exp (Complex.I * φ) = -ray φ R by unfold ray; ring,
      Complex.neg_re, ray_re]
  rw [norm_mul, norm_mul, norm_mul, e2, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg Real.pi_pos.le]
  change _ * ‖besselIC 0 (ray φ R)‖ / _ = _
  have := Real.pi_ne_zero
  field_simp

lemma cos_pos_of_lt {φ : ℝ} (hφ : |φ| < Real.pi / 2) : 0 < Real.cos φ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hφ).1], (abs_lt.mp hφ).2⟩

/-- `|I_0(R e^{iφ})| → ∞` for `|φ| < π/2`. -/
theorem norm_besselIC_zero_tendsto {φ : ℝ} (hφ : |φ| < Real.pi / 2) :
    Tendsto (fun R : ℝ => ‖besselIC 0 (ray φ R)‖) atTop atTop := by
  have hc := cos_pos_of_lt hφ
  have hg : Tendsto (fun R : ℝ => Real.exp (R * Real.cos φ) / Real.sqrt R) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.const_mul_atTop hc)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hR), mul_assoc, Real.mul_self_sqrt hR.le]
    linarith [Real.add_one_le_exp (R * Real.cos φ)]
  have h := (norm_zero_asymp hφ).pos_mul_atTop (div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos) hg
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have := (Real.sqrt_pos.mpr hR).ne'
  rw [Real.exp_neg]
  field_simp

/-- The constant test function sees only the zeroth mode. -/
lemma pair_one_rawSum (N : ℕ) (w : ℂ) : pair (fun _ => 1) (rawSum N w) = 2 * Real.pi * besselIC 0 w := by
  simpa using pair_exp_rawSum (N := N) (k := 0) (by simp) w

/-- For `|φ| < π/2`, without normalization, the modulus of the pairing tends to infinity in the joint
limit whenever `f(0) ≠ 0`. -/
theorem raw_unbounded {φ : ℝ} (hφ : |φ| < Real.pi / 2) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) (h0 : f 0 ≠ 0) :
    Tendsto (fun p : ℕ × ℝ => ‖pair f (rawSum p.1 (ray φ p.2))‖) (atTop ×ˢ atTop) atTop := by
  have h1 := (joint_limit hφ hf hp).norm
  have hpos : 0 < ‖(2 * Real.pi * f 0 : ℂ)‖ := norm_pos_iff.mpr
    (mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') h0)
  have h2 := h1.pos_mul_atTop hpos ((norm_besselIC_zero_tendsto hφ).comp tendsto_snd)
  refine h2.congr' ?_
  filter_upwards [(tendsto_snd (f := (atTop : Filter ℕ)) (g := (atTop : Filter ℝ))).eventually
    (besselIC_zero_ne hφ)] with p hz
  simp only [Function.comp_apply]
  rw [pair_normSum_eq_div, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

/-! ## Pointwise -/

/-- For `|φ| < π/2`, at fixed cutoff the normalized sum tends to the phase window sum. -/
theorem normSum_volume {φ : ℝ} (hφ : |φ| < Real.pi / 2) (N : ℕ) (t : ℝ) :
    Tendsto (fun R : ℝ => normSum N (ray φ R) t) atTop (𝓝 (phaseWindowSum t N)) := by
  have h : Tendsto (fun R : ℝ => ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      Complex.exp (Complex.I * d * t) * mode d (ray φ R)) atTop
      (𝓝 (∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp (Complex.I * d * t) * 1)) :=
    tendsto_finsetSum _ fun d _ => (mode_tendsto hφ d).const_mul _
  simp only [mul_one] at h
  refine h.congr fun R => ?_
  unfold normSum rawSum mode
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- No angle has a finite volume-first iterated limit, on any ray with `|φ| < π/2`. -/
theorem no_pointwise_volume_first {φ : ℝ} (hφ : |φ| < Real.pi / 2) (t : ℝ) (L : ℂ) :
    ¬ IteratedLimit (fun (N : ℕ) (R : ℝ) => normSum N (ray φ R) t) atTop atTop L := by
  rintro ⟨g, hg, hL⟩
  refine Audits.ANOM_001_17.no_pointwise_limit t L (hL.congr' ?_)
  filter_upwards [hg] with N hN
  exact tendsto_nhds_unique hN (normSum_volume hφ N t)

/-- No angle has a finite joint limit, on any ray with `|φ| < π/2`. -/
theorem no_pointwise_joint {φ : ℝ} (hφ : |φ| < Real.pi / 2) (t : ℝ) (L : ℂ) :
    ¬ Tendsto (fun p : ℕ × ℝ => normSum p.1 (ray φ p.2) t) (atTop ×ˢ atTop) (𝓝 L) := by
  intro h
  refine no_pointwise_volume_first hφ t L ⟨fun N => phaseWindowSum t N,
    Eventually.of_forall fun N => normSum_volume hφ N t, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h (ε / 2) (by linarith))
  filter_upwards [hpa] with N hN
  have h3 : dist (phaseWindowSum t N) L ≤ ε / 2 :=
    le_of_tendsto ((normSum_volume hφ N t).dist tendsto_const_nhds) (hpb.mono fun R hR => (hab hN hR).le)
  linarith

/-- All sectors first, `|φ| < π/2` and `cos t < 1`: the normalized density tends to zero. -/
theorem density_tendsto_zero {φ : ℝ} (hφ : |φ| < Real.pi / 2) {t : ℝ} (ht : Real.cos t < 1) :
    Tendsto (fun R : ℝ => Complex.exp (ray φ R * Real.cos t) / besselIC 0 (ray φ R)) atTop (𝓝 0) := by
  have hc := cos_pos_of_lt hφ
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hb : 0 < Real.cos φ * (1 - Real.cos t) := mul_pos hc (by linarith)
  have h1 : Tendsto (fun R : ℝ => Real.sqrt R * Real.exp (-(R * (Real.cos φ * (1 - Real.cos t))))) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) _ hb
    refine h.congr fun R => ?_
    rw [Real.sqrt_eq_rpow]; congr 2; ring
  have hk : Real.sqrt (Real.pi / 2) / Real.pi ≠ 0 :=
    (div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos).ne'
  have h2 := h1.div (norm_zero_asymp hφ) hk
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), besselIC_zero_ne hφ] with R hR hz
  have a1 := (Real.sqrt_pos.mpr hR).ne'
  have a2 := norm_ne_zero_iff.mpr hz
  have e : (ray φ R * (Real.cos t : ℂ)).re = R * Real.cos φ * Real.cos t := by
    rw [mul_comm, Complex.re_ofReal_mul, ray_re]; ring
  simp only [Pi.div_apply]
  rw [norm_div, Complex.norm_exp, e, show -(R * (Real.cos φ * (1 - Real.cos t))) =
    -(R * Real.cos φ) + R * Real.cos φ * Real.cos t by ring, Real.exp_add]
  have a3 := (Real.exp_pos (-(R * Real.cos φ))).ne'
  field_simp

/-- All sectors first, `|φ| < π/2` and `cos t = 1`: the modulus of the normalized density tends to
infinity. -/
theorem density_tendsto_atTop {φ : ℝ} (hφ : |φ| < Real.pi / 2) {t : ℝ} (ht : Real.cos t = 1) :
    Tendsto (fun R : ℝ => ‖Complex.exp (ray φ R * Real.cos t) / besselIC 0 (ray φ R)‖) atTop atTop := by
  have hk : 0 < Real.sqrt (Real.pi / 2) / Real.pi := div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  have h := ((norm_zero_asymp hφ).inv₀ hk.ne').pos_mul_atTop (inv_pos.mpr hk) Real.tendsto_sqrt_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), besselIC_zero_ne hφ] with R hR hz
  have a1 := (Real.sqrt_pos.mpr hR).ne'
  have a2 := norm_ne_zero_iff.mpr hz
  rw [ht, Complex.ofReal_one, mul_one, norm_div, Complex.norm_exp, ray_re, Real.exp_neg]
  have a3 := (Real.exp_pos (R * Real.cos φ)).ne'
  field_simp

/-! ## The paper's variables -/

lemma normSum_periodic (N : ℕ) (w : ℂ) : Function.Periodic (normSum N w) (2 * Real.pi) := by
  intro t
  have h : ∀ d : ℤ, Complex.exp (Complex.I * d * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * d * t) := by
    intro d
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨d, by push_cast; ring⟩
  unfold normSum rawSum
  simp only [h]

/-- Shifting the angle of the sum shifts the test function. -/
lemma pair_shift {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi)) (N : ℕ) (w : ℂ) (s : ℝ) :
    pair f (fun θ => normSum N w (θ + s)) = pair (fun t => f (t - s)) (normSum N w) := by
  have hf' : Function.Periodic (fun t => f (t - s)) (2 * Real.pi) := hp.sub_const s
  have hg := hf'.mul (normSum_periodic N w)
  have h := intervalIntegral.integral_comp_add_right (a := -Real.pi) (b := Real.pi)
    ((fun t => f (t - s)) * normSum N w) s
  have h2 := hg.intervalIntegral_add_eq (-Real.pi + s) (-Real.pi)
  rw [show -Real.pi + s + 2 * Real.pi = Real.pi + s by ring,
    show -Real.pi + 2 * Real.pi = Real.pi by ring] at h2
  rw [h2] at h
  simp only [Pi.mul_apply, add_sub_cancel_right] at h
  exact h

/-- `I_{Δn}(2z) (-1)^{N_f Δn} e^{iΔn(ᾱ+θ)}`, the sector partition function `Z_{Δn}` with `z = iκ_{N_f}VT`. -/
def sector (Nf : ℕ) (α θ : ℝ) (z : ℂ) (d : ℤ) : ℂ :=
  besselIC d (2 * z) * (-1 : ℂ) ^ (Nf * d) * Complex.exp (Complex.I * d * (α + θ))

/-- `∑_{|Δn| ≤ N} Z_{Δn}`. -/
def partition (Nf N : ℕ) (α : ℝ) (z : ℂ) (θ : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), sector Nf α θ z d

lemma partition_eq (Nf N : ℕ) (α : ℝ) (z : ℂ) (θ : ℝ) :
    partition Nf N α z θ = rawSum N (2 * z) (θ + (α + Nf * Real.pi)) := by
  unfold partition rawSum sector
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : (-1 : ℂ) ^ ((Nf : ℤ) * d) = Complex.exp (Complex.I * d * (Nf * Real.pi)) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]; congr 1; push_cast; ring
  rw [h, mul_assoc, ← Complex.exp_add, mul_comm]
  congr 2; push_cast; ring

/-- `∫ f(θ) Z_N(θ) dθ / I_0(2z)`. -/
def partitionPair (Nf N : ℕ) (α : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (∫ θ in (-Real.pi)..Real.pi, f θ * partition Nf N α z θ) / besselIC 0 (2 * z)

lemma partitionPair_eq (Nf N : ℕ) (α : ℝ) {f : ℝ → ℂ} (hp : Function.Periodic f (2 * Real.pi)) (z : ℂ) :
    partitionPair Nf N α f z = pair (fun t => f (t - (α + Nf * Real.pi))) (normSum N (2 * z)) := by
  rw [← pair_shift hp]
  unfold partitionPair pair normSum
  simp_rw [partition_eq]
  rw [div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr fun t _ => by ring

lemma minkowski_ray (κ ε x : ℝ) : 2 * (Complex.I * κ * x * Complex.exp (-Complex.I * ε)) =
    ray (Real.pi / 2 - ε) (2 * κ * x) := by
  unfold ray
  rw [show Complex.I * ((Real.pi / 2 - ε : ℝ) : ℂ) = Real.pi / 2 * Complex.I + -Complex.I * ε by
    push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  push_cast; ring

/-- Limits of a function of `(N, R)` at `R = c x`, `c > 0`. -/
lemma limits_scale {F : ℕ → ℝ → ℂ} {L : ℂ} {c : ℝ} (hc : 0 < c)
    (hj : Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ atTop) (𝓝 L))
    (hv : IteratedLimit F atTop atTop L) (hs : IteratedLimit (fun R N => F N R) atTop atTop L) :
    Tendsto (fun p : ℕ × ℝ => F p.1 (c * p.2)) (atTop ×ˢ atTop) (𝓝 L) ∧
    IteratedLimit (fun N x => F N (c * x)) atTop atTop L ∧
    IteratedLimit (fun x N => F N (c * x)) atTop atTop L := by
  have hm : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  refine ⟨hj.comp (tendsto_id.prodMap hm), ?_, ?_⟩
  · obtain ⟨g, hg, hL⟩ := hv
    exact ⟨g, hg.mono fun N hN => hN.comp hm, hL⟩
  · obtain ⟨g, hg, hL⟩ := hs
    exact ⟨fun x => g (c * x), hm.eventually hg, hL.comp hm⟩

/-- `partitionPair` along any path `2z(x) = ray φ (c x)`, `c > 0`, `|φ| < π/2`: joint limit and both
iterated limits. -/
theorem partitionPair_limits (Nf : ℕ) (α : ℝ) {φ c : ℝ} (hφ : |φ| < Real.pi / 2) (hc : 0 < c)
    {z : ℝ → ℂ} (hz : ∀ x, 2 * z x = ray φ (c * x)) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Function.Periodic f (2 * Real.pi)) :
    Tendsto (fun p : ℕ × ℝ => partitionPair Nf p.1 α f (z p.2)) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f (-(α + Nf * Real.pi)))) ∧
    IteratedLimit (fun (N : ℕ) (x : ℝ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (-(α + Nf * Real.pi))) ∧
    IteratedLimit (fun (x : ℝ) (N : ℕ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (-(α + Nf * Real.pi))) := by
  have hg : ContDiff ℝ 1 fun t => f (t - (α + Nf * Real.pi)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  have hgp : Function.Periodic (fun t => f (t - (α + Nf * Real.pi))) (2 * Real.pi) := hp.sub_const _
  have h := limits_scale hc (joint_limit hφ hg hgp) (volume_first hφ hg hgp) (sum_first hφ hg hgp)
  simp only [zero_sub, ← hz, ← partitionPair_eq _ _ _ hp] at h
  exact h

/-- Damped Minkowski argument `z = iκx e^{-iε}`, `κ > 0`, fixed `0 < ε < π`. -/
theorem partition_minkowski (Nf : ℕ) (α : ℝ) {κ ε : ℝ} (hκ : 0 < κ) (h0 : 0 < ε) (h1 : ε < Real.pi)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    let z : ℝ → ℂ := fun x => Complex.I * κ * x * Complex.exp (-Complex.I * ε)
    Tendsto (fun p : ℕ × ℝ => partitionPair Nf p.1 α f (z p.2)) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f (-(α + Nf * Real.pi)))) ∧
    IteratedLimit (fun (N : ℕ) (x : ℝ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (-(α + Nf * Real.pi))) ∧
    IteratedLimit (fun (x : ℝ) (N : ℕ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (-(α + Nf * Real.pi))) :=
  partitionPair_limits Nf α (φ := Real.pi / 2 - ε) (c := 2 * κ)
    (abs_lt.mpr ⟨by linarith, by linarith⟩) (by positivity) (minkowski_ray κ ε) hf hp

lemma real_ray (κ x : ℝ) : 2 * ((κ : ℂ) * x) = ray 0 (2 * κ * x) := by
  unfold ray
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast; ring

/-- Real argument `z = κx`, `κ > 0`. -/
theorem partition_real (Nf : ℕ) (α : ℝ) {κ : ℝ} (hκ : 0 < κ)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    let z : ℝ → ℂ := fun x => κ * x
    Tendsto (fun p : ℕ × ℝ => partitionPair Nf p.1 α f (z p.2)) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f (-(α + Nf * Real.pi)))) ∧
    IteratedLimit (fun (N : ℕ) (x : ℝ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (-(α + Nf * Real.pi))) ∧
    IteratedLimit (fun (x : ℝ) (N : ℕ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (-(α + Nf * Real.pi))) := by
  have hc : 0 < 2 * κ := by positivity
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; exact Real.pi_div_two_pos
  exact partitionPair_limits Nf α h0 hc (real_ray κ) hf hp

/-- The ray at `ε - π/2` reflected into the left half-plane. -/
lemma exists_left_ray {ε : ℝ} (h0 : 0 < ε) (h1 : ε < Real.pi) :
    ∃ φ : ℝ, Real.pi / 2 < |φ| ∧ |φ| ≤ Real.pi ∧
      ∀ R, ray φ R = -ray (ε - Real.pi / 2) R := by
  rcases le_or_gt (ε - Real.pi / 2) 0 with h | h
  · refine ⟨ε + Real.pi / 2, ?_, ?_, fun R => ?_⟩
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
    · unfold ray
      rw [show Complex.I * ((ε + Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((ε - Real.pi / 2 : ℝ) : ℂ) + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · refine ⟨ε - 3 * Real.pi / 2, ?_, ?_, fun R => ?_⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg (by linarith)]; linarith
    · unfold ray
      rw [show Complex.I * ((ε - 3 * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((ε - Real.pi / 2 : ℝ) : ℂ) - Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]; ring

/-- `partitionPair` along any path `2z(x) = ray φ (c x)`, `c > 0`, in the left half-plane. -/
theorem partitionPair_limits_left (Nf : ℕ) (α : ℝ) {φ c : ℝ} (hφ1 : Real.pi / 2 < |φ|)
    (hφ2 : |φ| ≤ Real.pi) (hc : 0 < c) {z : ℝ → ℂ} (hz : ∀ x, 2 * z x = ray φ (c * x)) {f : ℝ → ℂ}
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    Tendsto (fun p : ℕ × ℝ => partitionPair Nf p.1 α f (z p.2)) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f (Real.pi - (α + Nf * Real.pi)))) ∧
    IteratedLimit (fun (N : ℕ) (x : ℝ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (Real.pi - (α + Nf * Real.pi))) ∧
    IteratedLimit (fun (x : ℝ) (N : ℕ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (Real.pi - (α + Nf * Real.pi))) := by
  have hg : ContDiff ℝ 1 fun t => f (t - (α + Nf * Real.pi)) :=
    hf.comp (contDiff_id.sub contDiff_const)
  have hgp : Function.Periodic (fun t => f (t - (α + Nf * Real.pi))) (2 * Real.pi) := hp.sub_const _
  have hit := iterated_limits_left hφ1 hφ2 hg hgp
  have h := limits_scale hc (joint_limit_left hφ1 hφ2 hg hgp) hit.1 hit.2
  simp only [← hz, ← partitionPair_eq _ _ _ hp] at h
  exact h

lemma reversed_ray (κ ε x : ℝ) : 2 * (Complex.I * κ * x * Complex.exp (Complex.I * ε)) =
    -ray (ε - Real.pi / 2) (2 * κ * x) := by
  have h := minkowski_ray κ (Real.pi - ε) x
  rw [show Real.pi / 2 - (Real.pi - ε) = ε - Real.pi / 2 by ring] at h
  rw [← h, show -Complex.I * ((Real.pi - ε : ℝ) : ℂ) = Complex.I * ε - Real.pi * Complex.I by
    push_cast; ring, Complex.exp_sub, Complex.exp_pi_mul_I]
  ring

/-- Reversed damping `z = iκx e^{+iε}`, `κ > 0`, fixed `0 < ε < π`: the same three limits exist, with
`f` evaluated at `π - (ᾱ + N_f π)` instead of `-(ᾱ + N_f π)`. -/
theorem partition_minkowski_reversed (Nf : ℕ) (α : ℝ) {κ ε : ℝ} (hκ : 0 < κ) (h0 : 0 < ε)
    (h1 : ε < Real.pi) {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f (2 * Real.pi)) :
    let z : ℝ → ℂ := fun x => Complex.I * κ * x * Complex.exp (Complex.I * ε)
    Tendsto (fun p : ℕ × ℝ => partitionPair Nf p.1 α f (z p.2)) (atTop ×ˢ atTop)
      (𝓝 (2 * Real.pi * f (Real.pi - (α + Nf * Real.pi)))) ∧
    IteratedLimit (fun (N : ℕ) (x : ℝ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (Real.pi - (α + Nf * Real.pi))) ∧
    IteratedLimit (fun (x : ℝ) (N : ℕ) => partitionPair Nf N α f (z x)) atTop atTop
      (2 * Real.pi * f (Real.pi - (α + Nf * Real.pi))) := by
  have hc : 0 < 2 * κ := by positivity
  obtain ⟨φ, h2, h3, h4⟩ := exists_left_ray h0 h1
  exact partitionPair_limits_left Nf α h2 h3 hc
    (fun x => (reversed_ray κ ε x).trans (h4 _).symm) hf hp

/-! ## Provenance -/

/-- Provenance for the paper-variable form of the normalized limits. -/
def eq07_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_107.partition_minkowski"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1441
    lineEnd := 1451
    latexLabel := some "eq:Zusual"
  }
  assumptions := ["Ai:2020ptm#ASSUMP-01", "Ai:2020ptm#ASSUMP-03", "Ai:2020ptm#ASSUMP-04"]
  validityLimits := ["Ai:2020ptm#LIMIT-01", "Ai:2020ptm#LIMIT-02"]
  signedBy := {
    github := "Jorge-Alda"
    model := "claude-opus-5-6"
    reasoningEffort := .high
  }

end

end LeanHEP.Topics.StrongCP.Extensions.T001_107
