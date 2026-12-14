/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Audits.ANOM_001_07
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mass derivative of the finite Bessel sum at fixed microscopic angle (T001-27)

Ai:2022htq (arXiv:2205.15093v1), CP_proceedings_arxiv.tex L57–64, L120–128,
L148–160 (EQ-03). We differentiate the finite sum before taking either limit.
The integer-order modified Bessel function is defined by its cosine integral.
The recurrence and fixed-order first correction are proved from that integral.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.AnalyticInsertion

open Filter Topology MeasureTheory Real
open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_07
open scoped ComplexConjugate

noncomputable section

def kernel (n : ℤ) (x t : ℝ) := exp (x * cos t) * cos (n * t)

lemma kernel_cont (n : ℤ) (x : ℝ) : Continuous (kernel n x) := by
  unfold kernel
  fun_prop

def coeff (n : ℤ) (x : ℝ) := ∫ t in (0 : ℝ)..π, kernel n x t

/-- Integer-order modified Bessel function of the first kind, cosine integral. -/
def besselI (n : ℤ) (x : ℝ) := coeff n x / π

/-- Divide by the common order-zero factor only after taking derivatives. -/
def normalized (n : ℤ) (x : ℝ) : ℂ := ↑(besselI n x / besselI 0 x)

lemma coeff_zero (x : ℝ) :
    coeff 0 x = ∫ t in (0 : ℝ)..π, exp (x * cos t) := by
  simp [coeff, kernel]

lemma coeff_pos (x : ℝ) : 0 < coeff 0 x := by
  rw [coeff_zero]
  exact intervalIntegral.integral_pos pi_pos (by fun_prop)
    (fun _ _ => (exp_pos _).le) ⟨0, ⟨le_rfl, pi_pos.le⟩, exp_pos _⟩

lemma besselI_zero_pos (x : ℝ) : 0 < besselI 0 x := div_pos (coeff_pos x) pi_pos

lemma normalized_eq (n : ℤ) (x : ℝ) :
    normalized n x = ↑(coeff n x / coeff 0 x) := by
  unfold normalized besselI
  rw [div_div_div_cancel_right₀ pi_ne_zero]

/-- Integrating the derivative of exp(x cos t) sin(nt) gives the recurrence. -/
lemma coeff_recurrence (n : ℤ) (x : ℝ) :
    (n : ℝ) * coeff n x = (x / 2) * (coeff (n - 1) x - coeff (n + 1) x) := by
  let f (t : ℝ) := exp (x * cos t) * sin (n * t)
  let g (t : ℝ) := (n : ℝ) * kernel n x t -
    x / 2 * (kernel (n - 1) x t - kernel (n + 1) x t)
  have hd (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) π) : HasDerivAt f (g t) t := by
    have d := ((Real.hasDerivAt_cos t).const_mul x).exp.mul
      (((hasDerivAt_id' t).const_mul (n : ℝ)).sin)
    convert d using 1
    dsimp [g, kernel]
    push_cast
    rw [sub_mul, add_mul, one_mul, cos_sub, cos_add]
    ring
  have hc : Continuous g := by unfold g kernel; fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  have hi (m : ℤ) := (kernel_cont m x).intervalIntegrable (0 : ℝ) π (μ := volume)
  unfold g at h
  rw [intervalIntegral.integral_sub ((hi n).const_mul _) (((hi _).sub (hi _)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi _) (hi _)] at h
  apply sub_eq_zero.mp
  simpa [coeff, f, sin_int_mul_pi] using h

theorem normalized_recurrence (x : ℝ) (hx : 0 < x) (n : ℤ) :
    (n : ℂ) * normalized n x / (x : ℂ) =
      besselDerivWeight normalized n x - normalized (n + 1) x := by
  unfold besselDerivWeight
  simp only [normalized_eq]
  have h := congrArg Complex.ofReal (coeff_recurrence n x)
  push_cast at h ⊢
  have hx' := Complex.ofReal_ne_zero.mpr hx.ne'
  have hz := Complex.ofReal_ne_zero.mpr (coeff_pos x).ne'
  field_simp
  linear_combination 2 * h

/-- Differentiation under the finite integral. The bound is uniform for |u - x| < 1. -/
theorem besselI_deriv (n : ℤ) (x : ℝ) :
    HasDerivAt (besselI n) ((besselI (n - 1) x + besselI (n + 1) x) / 2) x := by
  let d (u t : ℝ) := kernel n u t * cos t
  have hc (u : ℝ) : Continuous (d u) := (kernel_cont n u).mul continuous_cos
  have hb (t u : ℝ) (hu : u ∈ Metric.ball x 1) : ‖d u t‖ ≤ exp (|x| + 1) := by
    have hu' : |u| ≤ |x| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hu
      linarith [abs_sub_abs_le_abs_sub u x]
    have huc : u * cos t ≤ |x| + 1 := calc
      _ ≤ |u * cos t| := le_abs_self _
      _ ≤ |u| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      _ ≤ _ := hu'
    simp only [d, kernel, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      ((mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans (exp_le_exp.mpr huc))
  have hd (t u : ℝ) : HasDerivAt (fun v => kernel n v t) (d u t) u := by
    convert! (((hasDerivAt_id' u).mul_const (cos t)).exp.mul_const (cos (n * t))) using 1
    dsimp [d, kernel]
    ring
  have hi := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel n) (F' := d) (a := 0) (b := π) (μ := volume)
    (bound := fun _ => exp (|x| + 1)) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun u => (kernel_cont n u).aestronglyMeasurable)
    ((kernel_cont n x).intervalIntegrable _ _) (hc x).aestronglyMeasurable
    (Eventually.of_forall fun t _ => hb t) intervalIntegrable_const
    (Eventually.of_forall fun t _ u _ => hd t u)).2
  have he : (∫ t in (0 : ℝ)..π, d x t) = (coeff (n - 1) x + coeff (n + 1) x) / 2 := by
    unfold coeff
    rw [← intervalIntegral.integral_add ((kernel_cont _ _).intervalIntegrable _ _)
      ((kernel_cont _ _).intervalIntegrable _ _), ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [d, kernel]
    push_cast
    rw [sub_mul, add_mul, one_mul, cos_sub, cos_add]
    ring
  rw [he] at hi
  convert! hi.div_const π using 1
  unfold besselI
  ring

/-! ### A squeeze for order one

Write y = 1 - cos t, E = exp (x cos t). Integrate the derivatives of
E sin t and E sin t (1 + y). The latter controls the error at the far
endpoint using -u exp(u) ≤ 1, so only a linear lower bound on I₀ is needed.
-/

lemma coeff_lower {x : ℝ} (hx : 0 ≤ x) : π * x / 6 ≤ coeff 0 x := by
  rw [coeff_zero]
  have hπ := Real.pi_pos
  have hc : Continuous (fun t => exp (x * cos t)) := by fun_prop
  calc
    π * x / 6 = ∫ _ in (0 : ℝ)..π/3, x / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ ∫ t in (0 : ℝ)..π/3, exp (x * cos t) := by
      refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
        (hc.intervalIntegrable _ _) fun t ht => ?_
      have ht' := cos_le_cos_of_nonneg_of_le_pi ht.1 (by linarith : π/3 ≤ π) ht.2
      rw [cos_pi_div_three] at ht'
      linarith [mul_le_mul_of_nonneg_left ht' hx, add_one_le_exp (x * cos t)]
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl (by positivity) (by linarith)
      (Eventually.of_forall fun _ => (exp_pos _).le) (hc.intervalIntegrable _ _)

lemma far_endpoint (x t : ℝ) :
    -4 ≤ (2 + x * cos t) * (1 - cos t) ^ 2 * exp (x * cos t) := by
  have hu (u : ℝ) : -1 ≤ (2 + u) * exp u := by
    have h := add_one_le_exp (-u)
    rw [exp_neg] at h
    have h' := mul_le_mul_of_nonneg_right h (exp_pos u).le
    rw [inv_mul_cancel₀ (exp_pos u).ne'] at h'
    linarith [exp_pos u]
  have hc := mul_le_mul_of_nonneg_right (hu (x * cos t)) (sq_nonneg (1 - cos t))
  have hs : (1 - cos t) ^ 2 ≤ 4 := by nlinarith [neg_one_le_cos t, cos_le_one t]
  linarith

lemma first_bounds {x : ℝ} (hx : 0 ≤ x) :
    coeff 0 x ≤ (2*x+1) * (coeff 0 x - coeff 1 x) ∧
    (2*x-2) * (coeff 0 x - coeff 1 x) ≤ coeff 0 x + 4*π := by
  let f (t : ℝ) := exp (x * cos t) * sin t
  let g (t : ℝ) := (cos t - x * sin t ^ 2) * exp (x * cos t)
  let h (t : ℝ) := g t * (2 - cos t) + f t * sin t
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    convert! ((Real.hasDerivAt_cos t).const_mul x).exp.mul (Real.hasDerivAt_sin t) using 1
    unfold g
    ring
  have hd' (t : ℝ) : HasDerivAt (fun t => f t * (2 - cos t)) (h t) t := by
    simpa [h] using! (hd t).mul ((Real.hasDerivAt_cos t).const_sub 2)
  have ig : IntervalIntegrable g volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold g
    fun_prop
  have ih : IntervalIntegrable h volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold h g f
    fun_prop
  have zg : (∫ t in (0 : ℝ)..π, g t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) ig]
    simp [f]
  have zh : (∫ t in (0 : ℝ)..π, h t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd' t) ih]
    simp [f]
  let a (r t : ℝ) := kernel 0 x t - r * (kernel 0 x t - kernel 1 x t)
  have ik (n : ℤ) := (kernel_cont n x).intervalIntegrable (0 : ℝ) π (μ := volume)
  have ia (r : ℝ) : IntervalIntegrable (a r) volume 0 π :=
    (ik 0).sub (((ik 0).sub (ik 1)).const_mul r)
  have ea (r : ℝ) : (∫ t in (0 : ℝ)..π, a r t) =
      coeff 0 x - r * (coeff 0 x - coeff 1 x) := by
    unfold a coeff
    rw [intervalIntegral.integral_sub (ik 0) (((ik 0).sub (ik 1)).const_mul r),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (ik 0) (ik 1)]
  constructor
  · have hl : ∀ t ∈ Set.Icc (0 : ℝ) π, a (2*x+1) t ≤ g t := by
      intro t _
      have hs : g t - a (2*x+1) t = x * (1 - cos t)^2 * exp (x * cos t) := by
        simp [g, a, kernel]
        linear_combination -x * exp (x * cos t) * (sin_sq_add_cos_sq t)
      exact sub_nonneg.mp (hs.symm ▸ (by positivity : 0 ≤ x * (1 - cos t)^2 * exp (x * cos t)))
    have hh := intervalIntegral.integral_mono_on pi_pos.le (ia _) ig hl
    rw [ea, zg] at hh
    exact sub_nonpos.mp hh
  · have hu : ∀ t ∈ Set.Icc (0 : ℝ) π, h t ≤ a (2*x-2) t + 4 := by
      intro t _
      have hs : a (2*x-2) t - h t = (2 + x * cos t) * (1 - cos t)^2 * exp (x * cos t) := by
        simp [h, g, f, a, kernel]
        linear_combination (x * (2 - cos t) - 1) * exp (x * cos t) * (sin_sq_add_cos_sq t)
      linarith [far_endpoint x t]
    have hh := intervalIntegral.integral_mono_on pi_pos.le ih
      ((ia _).add (intervalIntegrable_const (c := (4 : ℝ)))) hu
    rw [zh, intervalIntegral.integral_add (ia _) intervalIntegrable_const, ea,
      intervalIntegral.integral_const, smul_eq_mul] at hh
    linarith

lemma order_one :
    Tendsto (fun x : ℝ => x * (coeff 1 x / coeff 0 x - 1)) atTop (𝓝 (-1/2)) := by
  have inv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have lo : Tendsto (fun x : ℝ => x / (2*x+1)) atTop (𝓝 (1/2)) := by
    have hl := tendsto_const_nhds (x := (1 : ℝ)) |>.div (inv.const_add 2) (by norm_num)
    rw [add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp
    field_simp
  have up : Tendsto (fun x : ℝ => (x+24) / (2*x-2)) atTop (𝓝 (1/2)) := by
    have hu := ((inv.const_mul 24).const_add 1).div ((inv.const_mul 2).const_sub 2) (by norm_num)
    rw [mul_zero, mul_zero, add_zero, sub_zero] at hu
    refine hu.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := by linarith
    dsimp
    field_simp
  have hh : Tendsto (fun x => x * (coeff 0 x - coeff 1 x) / coeff 0 x) atTop (𝓝 (1/2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [div_le_div_iff₀ (by positivity) (coeff_pos x)]
      linear_combination x * (first_bounds hx.le).1
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx' : 0 < x := by linarith
      rw [div_le_div_iff₀ (coeff_pos x) (by linarith)]
      linear_combination x * (first_bounds hx'.le).2 + 24 * coeff_lower hx'.le
  rw [neg_div]
  refine hh.neg.congr' (Eventually.of_forall fun x => ?_)
  dsimp
  have hz := coeff_pos x
  field_simp
  ring

def correction (n : ℤ) : Prop :=
  Tendsto (fun x : ℝ => x * (coeff n x / coeff 0 x - 1)) atTop (𝓝 (-((n : ℝ)^2) / 2))

lemma leading {n : ℤ} (h : correction n) :
    Tendsto (fun x => coeff n x / coeff 0 x) atTop (𝓝 1) := by
  unfold correction at h
  have ht := (h.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))).add_const 1
  rw [mul_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  field_simp
  ring

lemma next_correction (n : ℤ) (h : correction (n-1)) (h' : correction n) :
    correction (n+1) := by
  unfold correction at h ⊢
  have ht := h.sub ((leading h').const_mul (2 * (n : ℝ)))
  rw [show -(((n - 1 : ℤ) : ℝ)^2) / 2 - 2 * (n : ℝ) * 1 =
        -(((n + 1 : ℤ) : ℝ)^2) / 2 by push_cast; ring] at ht
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  dsimp
  have hz := coeff_pos x
  field_simp
  linear_combination -2 * coeff_recurrence n x

lemma all_corrections (n : ℤ) : correction n := by
  induction n using Int.negInduction with
  | nat n =>
    induction n using Nat.twoStepInduction with
    | zero =>
      unfold correction
      simp [div_self (coeff_pos _).ne']
    | one =>
      unfold correction
      simpa using order_one
    | more n h h' =>
      rw [show ((n + 2 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 1 by omega]
      refine next_correction ((n+1 : ℕ) : ℤ) ?_ h'
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
      exact h
  | neg ih n =>
    have he (x : ℝ) : coeff (-(n : ℤ)) x = coeff n x := by
      simp [coeff, kernel, neg_mul]
    unfold correction
    simp only [he, Int.cast_neg, neg_sq]
    exact ih n

/-- Fixed-index expansion in the form needed by the finite-window limit theorems.
No exchange of an infinite series with a limit is involved. -/
theorem normalized_asymptotic : SubleadingSectorAsymptotic normalized where
  tendsto_one n := by
    have h := (Complex.continuous_ofReal.tendsto _).comp (leading (all_corrections n))
    simpa only [Function.comp_def, normalized_eq, Complex.ofReal_one] using h
  subleading_quad n := by
    have hc := all_corrections n
    unfold correction at hc
    have h := (Complex.continuous_ofReal.tendsto _).comp hc
    simp only [normalized_eq]
    simpa [Function.comp_def] using h

/-! ### Differentiating a complex mass

The fixed angle θ includes the phases of all other masses. Writing the
varying factor as z/‖z‖ avoids any branch cut for the argument.
-/

def strictWindow (N : ℕ) : Finset ℤ := Finset.Ioo (-(N : ℤ)) (N : ℤ)

lemma mem_strictWindow (n : ℤ) (N : ℕ) : n ∈ strictWindow N ↔ |n| < (N : ℤ) := by
  rw [strictWindow, Finset.mem_Ioo, abs_lt]

lemma strictWindow_succ (M : ℕ) :
    strictWindow (M + 1) = PhaseFactorizedSectorModel.sectorWindow M := by
  ext n
  simp only [strictWindow, PhaseFactorizedSectorModel.sectorWindow, Finset.mem_Ioo, Finset.mem_Icc]
  omega

/-- Fixed microscopic angle times the phase of the varying mass. -/
def phase (θ : ℝ) (z : ℂ) := phaseExp θ * (z / (‖z‖ : ℂ))

lemma phase_eq (θ : ℝ) {z : ℂ} (hz : z ≠ 0) : phase θ z = phaseExp (θ + z.arg) := by
  have he : z / (‖z‖ : ℂ) = Complex.exp (↑z.arg * Complex.I) := by
    rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)), mul_comm]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  unfold phase phaseExp
  rw [he, ← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The Wirtinger operator (∂₁ − i ∂₂)/2, using ordinary real derivatives. -/
def wirtinger (f : ℂ → ℂ) (z : ℂ) :=
  (deriv (fun t : ℝ => f (z + ↑t * 1)) 0 -
    Complex.I * deriv (fun t : ℝ => f (z + ↑t * Complex.I)) 0) / 2

def partition (β : ℝ → ℝ) (θ : ℝ) (N : ℕ) (Ω : ℝ) (z : ℂ) : ℂ :=
  ∑ n ∈ strictWindow N, phase θ z ^ n * ↑(besselI n (2 * β (Complex.normSq z) * Ω))

def rightInsertion (β : ℝ → ℝ) (θ : ℝ) (z : ℂ) (N : ℕ) (Ω : ℝ) : ℂ :=
  -wirtinger (partition β θ N Ω) z / ((Ω : ℂ) * partition β θ N Ω z)

def line (z v : ℂ) (t : ℝ) := z + ↑t * v

@[simp] lemma line_zero (z v : ℂ) : line z v 0 = z := by simp [line]

def du (z v : ℂ) : ℝ := 2 * (z.re * v.re + z.im * v.im)

lemma normSq_line (z v : ℂ) :
    HasDerivAt (fun t => Complex.normSq (line z v t)) (du z v) 0 := by
  have h (a b : ℝ) := (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).fun_pow 2
  convert (h z.re v.re).fun_add (h z.im v.im) using 1
  · ext t
    simp [line, Complex.normSq_apply, sq]
  · simp [du]
    ring

lemma norm_line {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t => (↑‖line z v t‖ : ℂ)) (↑(du z v) / (2 * ↑‖z‖)) 0 := by
  have hs (w : ℂ) : √(Complex.normSq w) = ‖w‖ := by
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  have he := ((normSq_line z v).sqrt (by simpa using (Complex.normSq_pos.mpr hz).ne')).ofReal_comp
  simpa only [line_zero, hs, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] using he

def slope (z v : ℂ) : ℂ := v / z - ↑(du z v) / (2 * ↑(Complex.normSq z))

lemma phase_line (θ : ℝ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t => phase θ (line z v t)) (phase θ z * slope z v) 0 := by
  have h : HasDerivAt (line z v) v 0 := by
    have hd := (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const v).const_add z)
    rw [Complex.ofReal_one, one_mul] at hd
    exact hd
  have hn := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hd := (h.fun_div (norm_line hz v) (by simpa using hn)).const_mul (phaseExp θ)
  convert! hd using 1
  simp only [phase, slope, line_zero, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  field_simp

lemma zpow_line {w : ℝ → ℂ} {a s : ℂ} (ha : a ≠ 0)
    (hw : HasDerivAt w (a * s) 0) (he : w 0 = a) (n : ℤ) :
    HasDerivAt (fun t => w t ^ n) (a ^ n * (n : ℂ) * s) 0 := by
  have hd := (hasDerivAt_zpow n (w 0) (Or.inl (he ▸ ha))).comp (h := w) 0 hw
  rw [he, zpow_sub₀ ha, zpow_one] at hd
  have hr : (n : ℂ) * (a ^ n / a) * (a * s) = a ^ n * n * s := by field_simp
  rw [hr] at hd
  exact hd

lemma phase_pow_line (θ : ℝ) (n : ℤ) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    HasDerivAt (fun t => phase θ (line z v t) ^ n)
      (phase θ z ^ n * (n : ℂ) * slope z v) 0 := by
  have hw : phase θ z ≠ 0 := by rw [phase_eq θ hz]; exact phaseExp_ne_zero _
  exact zpow_line hw (phase_line θ hz v) (by simp) n

def avg (n : ℤ) (x : ℝ) : ℂ := ↑((besselI (n - 1) x + besselI (n + 1) x) / 2)

def sectorSlope (θ : ℝ) (z : ℂ) (b' Ω x : ℝ) (v : ℂ) (n : ℤ) : ℂ :=
  phase θ z ^ n * ((n : ℂ) * slope z v * ↑(besselI n x) +
    avg n x * (2 * ↑b' * ↑Ω * ↑(du z v)))

variable {β : ℝ → ℝ} {z : ℂ} {b' : ℝ}

lemma comp_zero {f g : ℝ → ℝ} {a f' g' : ℝ} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' a) (he : f 0 = a) :
    HasDerivAt (fun t => g (f t)) (g' * f') 0 := by
  subst a
  exact hg.comp (h := f) 0 hf

lemma radial_line (hb : HasDerivAt β b' (Complex.normSq z)) (v : ℂ) (n : ℤ) (Ω : ℝ) :
    HasDerivAt (fun t => (↑(besselI n (2 * β (Complex.normSq (line z v t)) * Ω)) : ℂ))
      (avg n (2 * β (Complex.normSq z) * Ω) * (2 * ↑b' * ↑Ω * ↑(du z v))) 0 := by
  have hu := ((comp_zero (normSq_line z v) hb (by simp)).const_mul 2).mul_const Ω
  have hi := (comp_zero hu (besselI_deriv n (2 * β (Complex.normSq z) * Ω)) (by simp)).ofReal_comp
  have he : 2 * (b' * du z v) * Ω = 2 * b' * Ω * du z v := by ring
  rw [he, Complex.ofReal_mul] at hi
  simp only [avg, Complex.ofReal_mul, Complex.ofReal_ofNat] at hi ⊢
  exact hi

lemma partition_line (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (θ : ℝ) (N : ℕ) (Ω : ℝ) (v : ℂ) :
    HasDerivAt (fun t => partition β θ N Ω (line z v t))
      (∑ n ∈ strictWindow N, sectorSlope θ z b' Ω (2 * β (Complex.normSq z) * Ω) v n) 0 := by
  unfold partition
  refine HasDerivAt.fun_sum fun n _ => ?_
  have hd := (phase_pow_line θ n hz v).fun_mul (radial_line hb v n Ω)
  rw [line_zero, mul_assoc (phase θ z ^ n), mul_assoc (phase θ z ^ n), ← mul_add] at hd
  simpa only [sectorSlope, mul_assoc] using hd

lemma du_identity (z : ℂ) :
    (↑(du z 1) : ℂ) - Complex.I * ↑(du z Complex.I) = 2 * conj z := by
  apply Complex.ext <;> simp [du]

lemma slope_identity (hz : z ≠ 0) :
    slope z 1 - Complex.I * slope z Complex.I = 1 / z := by
  have hu := Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hz).ne'
  unfold slope
  have he := du_identity z
  have hi := Complex.I_sq
  have hc := Complex.mul_conj z
  field_simp
  linear_combination -z * he - 2 * (↑(Complex.normSq z) : ℂ) * hi - 2 * hc

lemma sector_identity (hz : z ≠ 0) (θ b' Ω x : ℝ) (n : ℤ) :
    (sectorSlope θ z b' Ω x 1 n - Complex.I * sectorSlope θ z b' Ω x Complex.I n) / 2 =
      phase θ z ^ n * ((n : ℂ) * ↑(besselI n x) / (2 * z) +
        avg n x * (2 * ↑b' * ↑Ω * conj z)) := by
  unfold sectorSlope
  linear_combination phase θ z ^ n * n * ↑(besselI n x) / 2 * (slope_identity hz) +
    phase θ z ^ n * avg n x * ↑b' * ↑Ω * (du_identity z)

/-- The term proportional to n is the phase contribution at fixed θ.
This identity precedes division, so it remains valid at zeros of the partition sum. -/
theorem partition_wirtinger (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (θ : ℝ) (N : ℕ) (Ω : ℝ) :
    wirtinger (partition β θ N Ω) z =
      ∑ n ∈ strictWindow N, phase θ z ^ n *
        ((n : ℂ) * ↑(besselI n (2 * β (Complex.normSq z) * Ω)) / (2 * z) +
          avg n (2 * β (Complex.normSq z) * Ω) * (2 * ↑b' * ↑Ω * conj z)) := by
  let f (v : ℂ) (t : ℝ) := partition β θ N Ω (line z v t)
  change (deriv (f 1) 0 - Complex.I * deriv (f Complex.I) 0) / 2 = _
  unfold f
  rw [(partition_line hz hb θ N Ω 1).deriv, (partition_line hz hb θ N Ω Complex.I).deriv,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun n _ => sector_identity hz θ b' Ω _ n

lemma partition_eq (β : ℝ → ℝ) (θ : ℝ) (hz : z ≠ 0) (M : ℕ) (Ω : ℝ) :
    partition β θ (M + 1) Ω z =
      phaseWeightedDen normalized (θ + z.arg) M (2 * β (Complex.normSq z) * Ω) *
        ↑(besselI 0 (2 * β (Complex.normSq z) * Ω)) := by
  unfold partition phaseWeightedDen
  rw [strictWindow_succ, phase_eq θ hz, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [normalized, Complex.ofReal_div, mul_assoc (phaseExp _ ^ n),
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne')]

lemma normalized_avg (n : ℤ) (x : ℝ) :
    besselDerivWeight normalized n x = avg n x / ↑(besselI 0 x) := by
  unfold besselDerivWeight normalized avg
  push_cast
  ring

lemma scaled_term (hz : z ≠ 0) {b Ω : ℝ} (hp : 0 < b) (hΩ : 0 < Ω)
    (b' : ℝ) (n : ℤ) (w : ℂ) :
    -(w * ((n : ℂ) * ↑(besselI n (2*b*Ω)) / (2 * z) +
      avg n (2*b*Ω) * (2 * ↑b' * ↑Ω * conj z))) =
      w * ((-2 * conj z * ↑b') * besselDerivWeight normalized n (2*b*Ω) -
        (↑b / z) * ((n : ℂ) * normalized n (2*b*Ω) / ↑(2*b*Ω))) *
        (↑Ω * ↑(besselI 0 (2*b*Ω))) := by
  rw [normalized_avg, normalized, Complex.ofReal_div]
  have h0 := Complex.ofReal_ne_zero.mpr (besselI_zero_pos (2*b*Ω)).ne'
  have hb := Complex.ofReal_ne_zero.mpr hp.ne'
  have hΩ' := Complex.ofReal_ne_zero.mpr hΩ.ne'
  push_cast
  field_simp
  ring

/-- The factor 2β in the change of variables x = 2βΩ is strictly positive. -/
lemma scale_tendsto {b : ℝ} (hp : 0 < b) :
    Tendsto (fun Ω : ℝ => 2 * b * Ω) atTop atTop :=
  tendsto_id.const_mul_atTop (by positivity : 0 < 2 * b)

/-- Nonvanishing holds eventually at each fixed *positive* strict cutoff, even
when the leading phase sum vanishes. -/
theorem partition_eventually_ne_zero (θ : ℝ) (hz : z ≠ 0) (hp : 0 < β (Complex.normSq z))
    {N : ℕ} (hN : 0 < N) : ∀ᶠ Ω in atTop, partition β θ N Ω z ≠ 0 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  filter_upwards [(scale_tendsto hp).eventually
    (phaseWeightedDen_eventually_ne_zero normalized_asymptotic (θ + z.arg) M)] with Ω h
  rw [partition_eq β θ hz]
  exact mul_ne_zero h (Complex.ofReal_ne_zero.mpr (besselI_zero_pos _).ne')

/-- The physical quotient at nonzero denominator is the combination (c−k)A + kB,
with the phase and the modulus both differentiated at fixed microscopic θ. -/
theorem rightInsertion_eq (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) (M : ℕ) {Ω : ℝ} (hΩ : 0 < Ω)
    (hD : partition β θ (M + 1) Ω z ≠ 0) :
    rightInsertion β θ z (M + 1) Ω =
      mixed normalized (-2 * conj z * ↑b') (↑(β (Complex.normSq z)) / z) (θ + z.arg) M
        (2 * β (Complex.normSq z) * Ω) := by
  have hx : 0 < 2 * β (Complex.normSq z) * Ω := by positivity
  rw [← insertion_eq _ _ _ _ _ (normalized_recurrence _ hx)]
  unfold rightInsertion insertion
  rw [div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hΩ.ne') hD),
    partition_eq β θ hz M Ω, partition_wirtinger hz hb, strictWindow_succ, phase_eq θ hz]
  let x := 2 * β (Complex.normSq z) * Ω
  have hden : phaseWeightedDen normalized (θ + z.arg) M x ≠ 0 := by
    rw [partition_eq β θ hz] at hD
    exact left_ne_zero_of_mul hD
  rw [mul_left_comm (↑Ω : ℂ) (phaseWeightedDen _ _ _ _),
    ← mul_assoc (_ / _) (phaseWeightedDen _ _ _ _), div_mul_cancel₀ _ hden,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => scaled_term hz hp hΩ b' n _

lemma eventually_mixed (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) (M : ℕ) :
    ∀ᶠ Ω in atTop, mixed normalized (-2 * conj z * ↑b') (↑(β (Complex.normSq z)) / z)
      (θ + z.arg) M (2 * β (Complex.normSq z) * Ω) = rightInsertion β θ z (M + 1) Ω := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    partition_eventually_ne_zero θ hz hp (Nat.succ_pos M)] with Ω hΩ hD
  exact (rightInsertion_eq θ hz hb hp M hΩ hD).symm

/-- Leading phase sum in the paper's strict regulator. -/
def strictSum (φ : ℝ) (N : ℕ) : ℂ := ∑ n ∈ strictWindow N, phaseExp φ ^ n

lemma strictSum_succ (φ : ℝ) (M : ℕ) : strictSum φ (M + 1) =
    PhaseFactorizedSectorModel.phaseWindowSum φ M := by
  rw [strictSum, strictWindow_succ, phaseWindowSum_eq_zpow]

/-- At reduced rational phases this also excludes q = 1 and every even q. -/
theorem strictSum_rat_eq_zero_iff (p : ℤ) {q N : ℕ} (hq : 0 < q)
    (hcop : Int.gcd p q = 1) (hN : 0 < N) :
    strictSum (2 * π * (p : ℝ) / q) N = 0 ↔ 1 < q ∧ q ∣ 2*N - 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [strictSum_succ, phaseWindowSum_rat_eq_zero_iff p hq hcop]
  rw [show 2 * M.succ - 1 = 2 * M + 1 by omega]

/-- Volume-first result on the regular windows. -/
theorem regular_limit (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + z.arg) N ≠ 0) :
    Tendsto (rightInsertion β θ z N) atTop (𝓝 (-2 * conj z * ↑b')) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [strictSum_succ] at hs
  exact ((regular normalized_asymptotic _ _ hs).comp (scale_tendsto hp)).congr'
    (eventually_mixed θ hz hb hp M)

/-- The phase derivative survives on the cancelling windows. -/
theorem exceptional_limit (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + z.arg) N = 0) :
    Tendsto (rightInsertion β θ z N) atTop
      (𝓝 (-2 * conj z * ↑b' - 2 * Complex.I * (↑(β (Complex.normSq z)) / z) *
        (Real.tan ((θ + z.arg) / 2) : ℂ))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [strictSum_succ] at hs
  exact ((exceptional normalized_asymptotic _ _ hs).comp (scale_tendsto hp)).congr'
    (eventually_mixed θ hz hb hp M)

/-! ### Removing the cutoff

Any one zero gives a period for the cancellation pattern. This gives
convergence or divergence for arbitrary phases without choosing a rational
representative for the angle.
-/

lemma cancellation_repeats {φ : ℝ} {M : ℕ} (hs : strictSum φ (M + 1) = 0)
    (a k : ℕ) :
    strictSum φ (a + k * (2*M+1) + 1) = 0 ↔ strictSum φ (a + 1) = 0 := by
  rw [strictSum_succ, phaseWindowSum_eq_zero_iff] at hs
  rw [strictSum_succ, strictSum_succ, phaseWindowSum_eq_zero_iff, phaseWindowSum_eq_zero_iff,
    show 2 * (a + k * (2*M+1)) + 1 = (2*a+1) + (2*M+1) * (2*k) by ring,
    pow_add, pow_mul, hs.2, one_pow, mul_one]

lemma subsequence_value {f : ℕ → ℝ → ℂ} {L v : ℂ} (hl : IteratedLimit f atTop atTop L)
    (a M : ℕ) (hv : ∀ k : ℕ, Tendsto (f (a + k * (2*M+1) + 1)) atTop (𝓝 v)) :
    L = v := by
  obtain ⟨g, hg, hL⟩ := hl
  have ht : Tendsto (fun k : ℕ => a + k * (2*M+1) + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by
      have hk' := Nat.le_mul_of_pos_right k (by omega : 0 < 2*M+1)
      omega⟩
  apply tendsto_nhds_unique (hL.comp ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ht.eventually hg] with k hk
  exact tendsto_nhds_unique (hv k) hk

/-- A single cancelling window forces nonexistence of the subsequent cutoff limit. -/
theorem no_outer_of_zero (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) {N : ℕ} (hN : 0 < N)
    (hs : strictSum (θ + z.arg) N = 0) :
    ¬ ∃ L : ℂ, IteratedLimit (rightInsertion β θ z) atTop atTop L := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rintro ⟨L, hL⟩
  have hs₁ : strictSum (θ + z.arg) (0 + 1) ≠ 0 := by
    rw [strictSum_succ, phaseWindowSum_eq_zpow]
    simp [PhaseFactorizedSectorModel.sectorWindow]
  have hl := subsequence_value hL 0 M (fun k =>
    regular_limit θ hz hb hp (Nat.succ_pos _) (mt (cancellation_repeats hs 0 k).mp hs₁))
  have hr := subsequence_value hL M M (fun k =>
    exceptional_limit θ hz hb hp (Nat.succ_pos _) ((cancellation_repeats hs M k).mpr hs))
  rw [strictSum_succ] at hs
  apply one_sub_two_I_tan_ne_one hs
  apply mul_left_cancel₀ (div_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hz)
  linear_combination hl - hr

/--
**Summary:** At fixed θ, a nonzero mass and positive differentiable β, the strict
volume-first right insertion has an iterated limit exactly when every positive
cutoff has nonzero leading phase sum. Its value is then −2 z̄ β′.
- **Inspire Key:** Ai:2022htq (arXiv:2205.15093v1)
- **LaTeX Source:** CP_proceedings_arxiv.tex L151–157 (Ai:2022htq#EQ-03)
- **Assumptions:** Ai:2022htq#ASSUMP-01 and #ASSUMP-02 motivate the Bessel model.
- **Validity Limits:** Ai:2022htq#LIMIT-01, positive real volume tending to infinity first.
- **Signed-By:** @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/
theorem rightInsertion_limit_iff (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) (L : ℂ) :
    IteratedLimit (rightInsertion β θ z) atTop atTop L ↔
      (∀ N : ℕ, 0 < N → strictSum (θ + z.arg) N ≠ 0) ∧ L = -2 * conj z * ↑b' := by
  constructor
  · intro h
    have hs : ∀ N : ℕ, 0 < N → strictSum (θ + z.arg) N ≠ 0 :=
      fun _ hN he => no_outer_of_zero θ hz hb hp hN he ⟨L, h⟩
    exact ⟨hs, subsequence_value h 0 0 fun k =>
      regular_limit θ hz hb hp (Nat.succ_pos _) (hs _ (Nat.succ_pos _))⟩
  · rintro ⟨hs, hL⟩
    refine ⟨fun _ => L, ?_, tendsto_const_nhds⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [hL]
    exact regular_limit θ hz hb hp hN (hs N hN)

/-- Every nontrivial reduced odd denominator gives two distinct subsequential values. -/
theorem odd_denominator_no_limit (θ : ℝ) (hz : z ≠ 0) (hb : HasDerivAt β b' (Complex.normSq z))
    (hp : 0 < β (Complex.normSq z)) (p : ℤ) {q : ℕ} (hq : 1 < q) (ho : Odd q)
    (hcop : Int.gcd p q = 1) (hφ : θ + z.arg = 2 * π * (p : ℝ) / q) :
    ¬ ∃ L : ℂ, IteratedLimit (rightInsertion β θ z) atTop atTop L := by
  obtain ⟨m, rfl⟩ := ho
  apply no_outer_of_zero θ hz hb hp (Nat.succ_pos m)
  rw [hφ, strictSum_rat_eq_zero_iff p (by omega) hcop (Nat.succ_pos m),
    show 2 * m.succ - 1 = 2 * m + 1 by omega]
  exact ⟨hq, dvd_refl _⟩

def t001_27_provenance : ProvenanceRecord where
  registryId := "Ai:2022htq#EQ-03"
  leanDecl := "LeanHEP.Topics.StrongCP.AnalyticInsertion.rightInsertion_limit_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2022htq"
    arxivEprint := "2205.15093v1"
    file := "CP_proceedings_arxiv.tex"
    lineStart := 151
    lineEnd := 157
    latexLabel := some "eq:finalcorrelators"
  }
  assumptions := ["Ai:2022htq#ASSUMP-01", "Ai:2022htq#ASSUMP-02"]
  validityLimits := ["Ai:2022htq#LIMIT-01"]
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

end

end LeanHEP.Topics.StrongCP.AnalyticInsertion
