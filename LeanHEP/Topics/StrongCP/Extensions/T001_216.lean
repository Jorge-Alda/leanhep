import Mathlib
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_60

/-!
# Fixed sectors and the two-flavour group integral

Leutwyler and Smilga, Phys. Rev. D 46 (1992) 5607, Eq. (8.15),
DOI 10.1103/PhysRevD.46.5607, evaluate the leading two-flavour group
integral. We take its mass and angle dependence as input. With
x proportional to volume, the normalization used here is I₁(xR)/(xR),
where R² = a²+b²+2ab cos t. A common constant cancels from both logarithmic
derivatives and sector ratios. The analytic continuation of this profile at
xR = 0 is 1/2.

The fixed-sector and Fourier-summed prescriptions are compared with
Ai:2024cnp, arXiv:2404.16026v2, `cpconservation.tex` L545–553
and `reply_to_recents.tex` L92. In the effective group integral, a and b
are positive and the integer Fourier index is fixed as x tends to infinity.
The first-mass derivative of the logarithm divided by x tends to one.
The absolutely convergent Fourier series at finite x recovers the angle weight. For R > 0
the corresponding mass and angle responses tend to (a+b cos t)/R and
−ab sin t/R. At a=b and t=π both derivatives vanish for every finite x.

This fixed-index independence agrees with the peak selection in T001-183.
The fixed-angle response retains the angle dependence, as in the
unrestricted dilute gas of T001-185. The functions differ. The gas
weight exp(2κx cos t) gives −2κ sin t, whereas the two-flavour result
contains R(t) in the denominator wherever R(t) > 0. For a,b,κ > 0 and
m = |n| > 0 the small-volume sector ratio starts at power 2m here and
at power m in the gas. For equal positive masses at π the two iterated
limits of the same symmetric-cutoff mass response differ. Taking x to
infinity first gives one, while taking the cutoff to infinity first gives zero.
These comparisons concern the model weights.

Signed by @arossia94, model gpt-6.2-astra, effort ultra.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_216
noncomputable section
open Real MeasureTheory Set Filter Topology
open scoped ContDiff BigOperators
open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.SmallVolumeConverse LeanHEP.Topics.StrongCP.AnalyticInsertion

/-- Squared two-flavour effective mass in the leading finite-volume weight. -/
def radSq (a b t : ℝ) : ℝ := a^2 + b^2 + 2*a*b*Real.cos t

/-- The order-one Bessel profile in the squared argument, including the origin. -/
def profile (y : ℝ) : ℝ := SmallVolumeConverse.besselF (1/2) 1 y

def weight (x a b t : ℝ) : ℝ := profile (x^2 * radSq a b t)

/-- Real Fourier coefficient of the even two-flavour weight. -/
def sector (n : ℤ) (x a b : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..Real.pi, Real.cos ((n:ℝ)*t) * weight x a b t) / Real.pi

theorem radSq_nonneg (a b t : ℝ) : 0 ≤ radSq a b t := by
  unfold radSq
  nlinarith [sq_nonneg (a+b*Real.cos t), sq_nonneg (b*Real.sin t),
    congrArg (fun z : ℝ => b^2*z) (Real.sin_sq_add_cos_sq t)]

theorem radSq_peak {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    radSq a b 0 = (a+b)^2 ∧
    ∀ t ∈ Set.Ioc 0 Real.pi, radSq a b t < (a+b)^2 := by
  constructor
  · simp [radSq]; ring
  intro t ht
  have H := Real.strictAntiOn_cos (show 0 ∈ Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show t ∈ Set.Icc 0 Real.pi from ⟨ht.1.le,ht.2⟩) ht.1
  simp only [Real.cos_zero] at H
  unfold radSq
  nlinarith [mul_pos (mul_pos ha hb) (sub_pos.mpr H)]

def radial (s : ℝ) : ℝ := profile (s^2)

theorem profile_zero : profile 0 = 1/2 := by norm_num [profile, besselF_zero]

theorem profile_pos {y : ℝ} (hy : 0 ≤ y) : 0 < profile y := by
  refine (summable_besselCoeff_mul (1/2) 1 y).tsum_pos ?_ (i := 0) ?_
  · intro j
    unfold besselCoeff
    positivity
  · norm_num [besselCoeff]

theorem profile_analyticAt (y : ℝ) : AnalyticAt ℝ profile y := by
  let c := besselCoeff (1/2) 1
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hr : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    have hc (j : ℕ) : 0 ≤ c j := by dsimp [c, besselCoeff]; positivity
    simp only [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs, abs_of_nonneg (hc _)]
    exact summable_besselCoeff_mul (1/2) 1 (r : ℝ)
  have he : profile = p.sum := by
    funext w
    exact (FormalMultilinearSeries.ofScalars_sum_eq c w).symm
  rw [he]
  apply (p.hasFPowerSeriesOnBall (by simp [hr])).analyticAt_of_mem
  simp [hr]

theorem profile_contDiff : ContDiff ℝ 1 profile :=
  contDiff_iff_contDiffAt.mpr fun y => (profile_analyticAt y).contDiffAt

theorem radial_deriv (s : ℝ) : deriv radial s = deriv profile (s^2) * (2*s) := by
  have hd : HasDerivAt profile (deriv profile (s^2)) (s^2) :=
    (profile_analyticAt (s^2)).differentiableAt.hasDerivAt
  have hs : HasDerivAt (fun u : ℝ => u^2) (2*s) s := by simpa using hasDerivAt_pow 2 s
  exact (hd.comp s hs).deriv

theorem besselI_one_eq_mul_radial (s : ℝ) : besselI 1 s = s * radial s := by
  simpa [radial, profile] using bessel_ansatz_all (1/2) 1 s

theorem radial_eq_bessel {s : ℝ} (hs : 0 < s) : radial s = besselI 1 s / s := by
  rw [besselI_one_eq_mul_radial]
  field_simp

theorem ratio_to_bessel_zero (n : ℤ) :
    Tendsto (fun s => besselI n s / besselI 0 s) atTop (𝓝 1) := by
  simpa only [besselI, div_div_div_cancel_right₀ Real.pi_ne_zero] using leading (all_corrections n)

theorem radial_log_slope : Tendsto (fun s => deriv radial s / radial s) atTop (𝓝 1) := by
  have hratio (n : ℤ) : Tendsto (fun s => besselI n s / besselI 1 s) atTop (𝓝 1) := by
    have h := (ratio_to_bessel_zero n).div (ratio_to_bessel_zero 1) one_ne_zero
    simp only [div_one] at h
    exact h.congr (fun s => div_div_div_cancel_right₀ (besselI_zero_pos s).ne' _ _)
  have hlim := (((hratio 0).add (hratio 2)).div_const 2).sub (tendsto_inv_atTop_zero (𝕜 := ℝ))
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hH : DifferentiableAt ℝ radial s := (profile_analyticAt (s^2)).differentiableAt.comp s
    (show DifferentiableAt ℝ (fun u : ℝ => u^2) s by fun_prop)
  have hi := (hasDerivAt_id' s).mul hH.hasDerivAt
  have hprod : (fun r : ℝ => r * radial r) = besselI 1 :=
    funext fun r => (besselI_one_eq_mul_radial r).symm
  change HasDerivAt (fun r : ℝ => r * radial r) _ s at hi
  rw [hprod] at hi
  have hd := hi.unique (besselI_deriv 1 s)
  norm_num at hd
  have hr := profile_pos (sq_nonneg s)
  change 0 < radial s at hr
  rw [besselI_one_eq_mul_radial]
  field_simp [hs.ne',hr.ne']
  nlinarith [hd]

/-- Differentiation in any scalar parameter entering the squared effective mass. -/
theorem log_profile_parameter_deriv {q : ℝ → ℝ} {w c : ℝ} (hd : HasDerivAt q c w)
    (hq : 0 ≤ q w) (x : ℝ) :
    deriv (fun u => log (profile (x^2 * q u))) w =
      deriv profile (x^2 * q w) * (x^2 * c) / profile (x^2 * q w) := by
  have hp : HasDerivAt profile (deriv profile (x^2*q w)) (x^2*q w) :=
    (profile_analyticAt _).differentiableAt.hasDerivAt
  exact ((hp.comp w (hd.const_mul (x^2))).log (profile_pos (mul_nonneg (sq_nonneg x) hq)).ne').deriv

/-- If the nonnegative squared mass is differentiable at a zero, its first-order response vanishes there at every volume. -/
theorem log_profile_parameter_zero {q : ℝ → ℝ} {w c : ℝ} (hd : HasDerivAt q c w)
    (hq : ∀ u, 0 ≤ q u) (hz : q w = 0) (x : ℝ) :
    deriv (fun u => log (profile (x^2 * q u))) w = 0 := by
  have hm : IsLocalMin q w := Eventually.of_forall (fun u => hz ▸ hq u)
  rw [log_profile_parameter_deriv hd (hq w), hm.hasDerivAt_eq_zero hd]
  ring

theorem log_profile_parameter_limit {q : ℝ → ℝ} {w c : ℝ} (hd : HasDerivAt q c w)
    (hq : 0 < q w) :
    Tendsto (fun x : ℝ => deriv (fun u => log (profile (x^2 * q u))) w / x)
      atTop (𝓝 (c / (2 * sqrt (q w)))) := by
  let r := sqrt (q w)
  have hr : 0 < r := sqrt_pos.2 hq
  have hrsq : r^2 = q w := Real.sq_sqrt hq.le
  have h := (radial_log_slope.comp (tendsto_id.atTop_mul_const hr)).mul_const (c / (2*r))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change deriv radial (x*r) / radial (x*r) * (c/(2*r)) = _
  rw [radial_deriv, radial, mul_pow, hrsq, log_profile_parameter_deriv hd hq.le]
  ring_nf
  field_simp [hx.ne', hr.ne']

theorem radSq_mass_hasDerivAt (a b t : ℝ) :
    HasDerivAt (fun u => radSq u b t) (2 * (a + b*cos t)) a := by
  have h := ((hasDerivAt_pow 2 a).add_const (b^2)).add
    ((((hasDerivAt_id' a).const_mul 2).mul_const b).mul_const (cos t))
  convert h using 1 <;> simp [radSq, Pi.add_def]
  ring

theorem radSq_angle_hasDerivAt (a b t : ℝ) :
    HasDerivAt (radSq a b) (2 * (-(a*b*sin t))) t := by
  have h := ((Real.hasDerivAt_cos t).const_mul (2*a*b)).const_add (a^2+b^2)
  convert h using 1
  · rfl
  · ring

theorem fixed_angle_mass_limit {a b t : ℝ} (h : 0 < radSq a b t) :
    Tendsto (fun x => deriv (fun u => log (weight x u b t)) a / x) atTop
      (𝓝 ((a + b*cos t) / sqrt (radSq a b t))) := by
  simpa only [weight, mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
    log_profile_parameter_limit (radSq_mass_hasDerivAt a b t) h

theorem fixed_angle_response_limit {a b t : ℝ} (h : 0 < radSq a b t) :
    Tendsto (fun x => deriv (fun u => log (weight x a b u)) t / x) atTop
      (𝓝 (-(a*b*sin t) / sqrt (radSq a b t))) := by
  simpa only [weight, mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)] using
    log_profile_parameter_limit (radSq_angle_hasDerivAt a b t) h

theorem fixed_angle_zero_responses {a b t : ℝ} (h : radSq a b t = 0) (x : ℝ) :
    deriv (fun u => log (weight x u b t)) a = 0 ∧
    deriv (fun u => log (weight x a b u)) t = 0 :=
  ⟨log_profile_parameter_zero (radSq_mass_hasDerivAt a b t) (fun u => radSq_nonneg u b t) h x,
   log_profile_parameter_zero (radSq_angle_hasDerivAt a b t) (radSq_nonneg a b) h x⟩

theorem degenerate_pi_responses (a x : ℝ) :
    weight x a a π = 1/2 ∧ deriv (fun u => log (weight x u a π)) a = 0 ∧
      deriv (fun u => log (weight x a a u)) π = 0 := by
  have h : radSq a a π = 0 := by simp [radSq]; ring
  exact ⟨by simp [weight, h, profile_zero], fixed_angle_zero_responses h x⟩

/-- The factor multiplying x times the finite-volume weight in its mass derivative.
The squared argument also covers the removable zero at equal masses. -/
def massFactor (x a b t : ℝ) : ℝ :=
  (2*x*(a+b*cos t)) * deriv profile (x^2*radSq a b t) / weight x a b t

theorem scalar_parametric_derivative {F D : ℝ → ℝ → ℝ}
    (hF : Continuous F.uncurry) (hD : Continuous D.uncurry)
    (hd : ∀ u t, HasDerivAt (fun v => F v t) (D u t) u) (a : ℝ) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..π, F u t) (∫ t in (0:ℝ)..π, D a t) a := by
  let S := Icc (a-1) (a+1) ×ˢ Icc (0:ℝ) π
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (s := S) (show S.Nonempty from ⟨(a,0),⟨⟨by linarith, by linarith⟩,⟨le_rfl,Real.pi_pos.le⟩⟩⟩)
    hD.norm.continuousOn
  have hcF (u : ℝ) : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have hcD (u : ℝ) : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume) (a := 0) (b := π)
    (bound := fun _ => ‖D.uncurry z‖) (Metric.ball_mem_nhds a zero_lt_one)
    (Eventually.of_forall fun u => (hcF u).aestronglyMeasurable)
    ((hcF a).intervalIntegrable _ _) (hcD a).aestronglyMeasurable
    (Eventually.of_forall fun t ht u hu => ?_) intervalIntegrable_const
    (Eventually.of_forall fun t _ u _ => hd u t)).2
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
  rw [uIoc_of_le Real.pi_pos.le] at ht
  exact hmax (show (u,t) ∈ S from ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ht.1.le,ht.2⟩)

theorem sector_mass_derivative (n : ℤ) (x a b : ℝ) :
    HasDerivAt (fun u => sector n x u b)
      (x * (∫ t in (0:ℝ)..π, cos ((n:ℝ)*t) * weight x a b t * massFactor x a b t) / π) a := by
  let F := fun u t => cos ((n:ℝ)*t) * weight x u b t
  let D := fun u t => cos ((n:ℝ)*t) * (deriv profile (x^2*radSq u b t) *
    (x^2*(2*(u+b*cos t))))
  have hdp := profile_contDiff.continuous_deriv le_rfl
  have hFc : Continuous F.uncurry := by
    change Continuous (fun z : ℝ × ℝ => cos ((n:ℝ)*z.2) * profile (x^2*radSq z.1 b z.2))
    unfold radSq
    have hc := profile_contDiff.continuous
    fun_prop
  have hDc : Continuous D.uncurry := by
    change Continuous (fun z : ℝ × ℝ => cos ((n:ℝ)*z.2) *
      (deriv profile (x^2*radSq z.1 b z.2) * (x^2*(2*(z.1+b*cos z.2)))))
    unfold radSq
    fun_prop
  have hd (u t : ℝ) : HasDerivAt (fun v => F v t) (D u t) u := by
    have hu := radSq_mass_hasDerivAt u b t
    exact (((profile_contDiff.differentiable (by decide) _).hasDerivAt.comp u (hu.const_mul (x^2))).const_mul _)
  have Hi := (scalar_parametric_derivative hFc hDc hd a).div_const π
  have he (t : ℝ) : D a t = x * (cos ((n:ℝ)*t) * weight x a b t * massFactor x a b t) := by
    have hne : weight x a b t ≠ 0 := (profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg a b t))).ne'
    dsimp [D,massFactor]
    field_simp [hne]
  simpa only [sector, F, he, intervalIntegral.integral_const_mul] using Hi

/-- The Bessel profile increases with its nonnegative squared argument. -/
theorem profile_monotone : MonotoneOn profile (Ici 0) := by
  intro u hu v hv huv
  unfold profile LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselF
  apply Summable.tsum_le_tsum (fun j => ?_)
    (LeanHEP.Topics.StrongCP.SmallVolumeConverse.summable_besselCoeff_mul _ _ _)
    (LeanHEP.Topics.StrongCP.SmallVolumeConverse.summable_besselCoeff_mul _ _ _)
  apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv j)
  unfold LeanHEP.Topics.StrongCP.SmallVolumeConverse.besselCoeff
  positivity

def radius (a b t : ℝ) : ℝ := sqrt (radSq a b t)

theorem radius_cont (a b : ℝ) : Continuous (radius a b) := by
  unfold radius radSq
  fun_prop

theorem radius_sq (a b t : ℝ) : (radius a b t)^2 = radSq a b t :=
  Real.sq_sqrt (radSq_nonneg ..)

theorem radial_weight (x a b t : ℝ) : radial (x * radius a b t) = weight x a b t := by
  simp [radial,weight,mul_pow,radius_sq]

theorem radius_peak {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    radius a b 0 = a+b ∧ ∀ t ∈ Ioc 0 π, radius a b t < radius a b 0 := by
  have H := radSq_peak ha hb
  refine ⟨by rw [radius,H.1,sqrt_sq (add_pos ha hb).le], ?_⟩
  intro t ht
  exact Real.sqrt_lt_sqrt (radSq_nonneg ..) ((H.2 t ht).trans_eq H.1.symm)

theorem massProjection_bound (a b t : ℝ) : |a+b*cos t| ≤ radius a b t := by
  have hi : (a+b*cos t)^2 ≤ radSq a b t := by
    unfold radSq
    nlinarith [sq_nonneg (b*sin t), congrArg (fun z : ℝ => b^2*z) (sin_sq_add_cos_sq t)]
  exact (Real.le_sqrt (abs_nonneg _) (radSq_nonneg ..)).mpr (by simpa using hi)

/-- Chain rule in radial coordinates. At a vanishing radius its mass projection
vanishes, so both sides are zero at every finite volume. -/
theorem massFactor_eq_radial (x a b t : ℝ) :
    massFactor x a b t = ((a+b*cos t) / radius a b t) *
      (deriv radial (x*radius a b t) / radial (x*radius a b t)) := by
  have H := massProjection_bound a b t
  by_cases hz : radius a b t = 0
  · rw [hz] at H ⊢
    have hz' : a+b*cos t = 0 := abs_nonpos_iff.mp H
    simp [massFactor,hz']
  · rw [radial_deriv, radial_weight, mul_pow, radius_sq]
    unfold massFactor
    field_simp [hz]

theorem massFactor_continuous (x a b : ℝ) : Continuous (massFactor x a b) := by
  have hc := profile_contDiff.continuous
  have hd := profile_contDiff.continuous_deriv le_rfl
  have hn (t : ℝ) : profile (x^2*radSq a b t) ≠ 0 :=
    (profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg ..))).ne'
  unfold massFactor weight
  apply Continuous.div _ _ hn <;> unfold radSq <;> fun_prop

/-- Uniform radial slope bound, including the removable point at zero. -/
theorem radial_slope_bounded : ∃ K : ℝ, 0 ≤ K ∧
    ∀ s ∈ Ici (0:ℝ), |deriv radial s / radial s| ≤ K := by
  let L := fun s => deriv radial s / radial s
  have hc : Continuous L := by
    have hrad : ContDiff ℝ 1 radial := profile_contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => s^2))
    exact (hrad.continuous_deriv le_rfl).div hrad.continuous (fun s => (profile_pos (sq_nonneg s)).ne')
  obtain ⟨A,hA⟩ := eventually_atTop.mp ((radial_log_slope.abs).eventually_le_const
    (by norm_num : |(1:ℝ)| < 2))
  obtain ⟨y,hy,hymax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (le_max_left 0 A))
    hc.abs.continuousOn
  refine ⟨max 2 |L y|, by positivity, ?_⟩
  intro s hs
  by_cases h : s ≤ max 0 A
  · exact (hymax (show s ∈ Icc 0 (max 0 A) from ⟨hs,h⟩)).trans (le_max_right _ _)
  · exact (hA s ((le_max_right 0 A).trans (le_of_not_ge h))).trans (le_max_left _ _)

/-- For fixed masses the mass factor is uniformly bounded over positive volumes and all angles. -/
theorem massFactor_bound (a b : ℝ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : ℝ, 0 < x → ∀ t : ℝ, |massFactor x a b t| ≤ K := by
  obtain ⟨K,hK,hs⟩ := radial_slope_bounded
  refine ⟨K,hK,?_⟩
  intro x hx t
  have hn : 0 ≤ radius a b t := Real.sqrt_nonneg _
  have hproj : |(a+b*cos t) / radius a b t| ≤ 1 := by
    by_cases hz : radius a b t = 0
    · simp [hz]
    · rw [abs_div, abs_of_nonneg hn, div_le_one (lt_of_le_of_ne hn (Ne.symm hz))]
      exact massProjection_bound ..
  rw [massFactor_eq_radial,abs_mul]
  simpa only [one_mul] using mul_le_mul hproj (hs _ (mul_nonneg hx.le hn)) (abs_nonneg _) zero_le_one

/-- A joint limit gives a fixed angular neighbourhood and a common volume
threshold for all points of that neighbourhood. -/
theorem uniform_at_peak {F : ℝ → ℝ → ℝ}
    (h : Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (atTop ×ˢ 𝓝 0) (𝓝 1)) :
    ∀ ε > 0, ∃ d > 0, ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc 0 d, |F x t - 1| ≤ ε := by
  intro ε hε
  obtain ⟨p,hp,q,hq,hpq⟩ := eventually_prod_iff.mp (h.eventually (Metric.ball_mem_nhds _ hε))
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hq
  refine ⟨d/2, half_pos hd, ?_⟩
  filter_upwards [hp] with x hx
  intro t ht
  have ht' : q t := hball (show t ∈ Metric.ball 0 d by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hd))
  have H := hpq hx ht'
  exact (show |F x t - 1| < ε by simpa [Metric.mem_ball, Real.dist_eq] using H).le

theorem massFactor_joint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun z : ℝ × ℝ => massFactor z.1 a b z.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
  have hp := (radius_peak ha hb).1
  have hR : Tendsto (fun z : ℝ × ℝ => radius a b z.2) (atTop ×ˢ 𝓝 0) (𝓝 (a+b)) :=
    hp ▸ ((radius_cont a b).tendsto 0).comp tendsto_snd
  have hX : Tendsto (fun z : ℝ × ℝ => z.1*radius a b z.2) (atTop ×ˢ 𝓝 0) atTop :=
    tendsto_fst.atTop_mul_pos (add_pos ha hb) hR
  have hG := (tendsto_const_nhds (x := a)).add
    ((tendsto_const_nhds (x := b)).mul (Real.continuous_cos.continuousAt.tendsto.comp
      (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 0))))
  have H := (hG.div hR (add_pos ha hb).ne').mul (radial_log_slope.comp hX)
  simpa only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Function.comp_def, massFactor_eq_radial, Real.cos_zero, mul_one, div_self (add_pos ha hb).ne'] using H

/-- For a positive monotone profile with logarithmic derivative eventually at least 1/2,
two distinct positive dilations separate by an arbitrarily large factor. -/
theorem profile_dilations_separate {H : ℝ → ℝ}
    (hc : Continuous H) (hd : ∀ s > 0, DifferentiableAt ℝ H s)
    (hp : ∀ s ≥ 0, 0 < H s) (hm : MonotoneOn H (Ici 0))
    (hg : ∀ᶠ s in atTop, H s / 2 ≤ deriv H s)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (K : ℝ) :
    ∀ᶠ x : ℝ in atTop, K * H (x*a) ≤ H (x*b) := by
  obtain ⟨S,hS⟩ := eventually_atTop.1 hg
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (S/a),
    eventually_ge_atTop ((2*K)/(b-a))] with x hx hxS hxK
  have hxa := mul_pos hx ha
  have hxab := mul_lt_mul_of_pos_left hab hx
  obtain ⟨c,hcI,hc'⟩ := exists_deriv_eq_slope H hxab hc.continuousOn
    (fun s hs => (hd s (hxa.trans hs.1)).differentiableWithinAt)
  have hcder := hS c (((div_le_iff₀ ha).mp hxS).trans hcI.1.le)
  have hmc := hm (show x*a ∈ Ici 0 from hxa.le)
    (show c ∈ Ici 0 from (hxa.trans hcI.1).le) hcI.1.le
  have hder : H (x*a) / 2 ≤ (H (x*b)-H (x*a)) / (x*b-x*a) := by linarith
  have hh := (le_div_iff₀ (sub_pos.mpr hxab)).mp hder
  have hk := (div_le_iff₀ (sub_pos.mpr hab)).mp hxK
  have hnon := (hp (x*a) hxa.le).le
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hnon]

/-- When the positive monotone profile has logarithmic derivative eventually at least 1/2,
every closed interval separated from the unique maximum of the continuous radius
carries an arbitrarily small fraction of the full mass at large dilation. -/
theorem peak_tail_small {H R : ℝ → ℝ} {L d : ℝ} (hd0 : 0 < d) (hdL : d ≤ L)
    (hc : Continuous H) (hD : ∀ s > 0, DifferentiableAt ℝ H s)
    (hp : ∀ s ≥ 0, 0 < H s) (hm : MonotoneOn H (Ici 0))
    (hg : ∀ᶠ s in atTop, H s / 2 ≤ deriv H s)
    (hr : Continuous R) (hrn : ∀ t ∈ Icc 0 L, 0 ≤ R t)
    (hmax : ∀ t ∈ Ioc 0 L, R t < R 0)
    {q : ℝ} (hq : 0 < q) :
    ∀ᶠ x : ℝ in atTop, (∫ t in d..L, H (x*R t)) ≤
      q * ∫ t in (0:ℝ)..L, H (x*R t) := by
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hdL) hr.continuousOn
  have hu0 := hd0.trans_le hu.1
  have hgap := hmax u ⟨hu0,hu.2⟩
  have hun := hrn u ⟨hu0.le,hu.2⟩
  obtain ⟨a,hua,ha⟩ := exists_between hgap
  obtain ⟨b,hab,hb⟩ := exists_between ha
  have hapos := hun.trans_lt hua
  obtain ⟨r,hr0,hrb⟩ := Metric.continuousAt_iff.mp hr.continuousAt (R 0-b) (sub_pos.mpr hb)
  let c := min (r/2) d
  have hc0 : 0 < c := lt_min (by positivity) hd0
  have hcL : c ≤ L := (min_le_right _ _).trans hdL
  have hcore : ∀ t ∈ Icc 0 c, b ≤ R t := by
    intro t ht
    have ht' : dist t 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_left _ _)) (by linarith)
    have hbound := hrb ht'
    rw [Real.dist_eq, abs_lt] at hbound
    linarith [hbound.1]
  let K := (L-d)/(q*c)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    profile_dilations_separate hc hD hp hm hg hapos hab K] with x hx hxsep
  have hcont : Continuous fun t => H (x*R t) := hc.comp (continuous_const.mul hr)
  have hnon : ∀ t ∈ Icc 0 L, 0 ≤ H (x*R t) :=
    fun t ht => (hp _ (mul_nonneg hx.le (hrn t ht))).le
  have ht := intervalIntegral.integral_mono_on (μ := volume) hdL
    (hcont.intervalIntegrable _ _) (g := fun _ => H (x*a)) intervalIntegrable_const
    (fun t ht => hm (mul_nonneg hx.le (hrn t ⟨(hd0.trans_le ht.1).le,ht.2⟩))
      (mul_nonneg hx.le hapos.le) (mul_le_mul_of_nonneg_left ((hu' ht).trans hua.le) hx.le))
  have hl := intervalIntegral.integral_mono_on (μ := volume) hc0.le
    (f := fun _ => H (x*b)) intervalIntegrable_const (hcont.intervalIntegrable _ _)
    (fun t ht => hm (mul_nonneg hx.le (hapos.trans hab).le)
      (mul_nonneg hx.le (hrn t ⟨ht.1,ht.2.trans hcL⟩))
      (mul_le_mul_of_nonneg_left (hcore t ht) hx.le))
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at ht hl
  have hcint := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 c (μ := volume)) (hcont.intervalIntegrable c L)
  have hrest := intervalIntegral.integral_nonneg (μ := volume) hcL
    (fun t ht => hnon t ⟨(hc0.le.trans ht.1),ht.2⟩)
  have hmass : c * H (x*b) ≤ ∫ t in (0:ℝ)..L, H (x*R t) := by linarith
  have hqc := mul_pos hq hc0
  have hK : q*c*K = L-d := by dsimp [K]; field_simp
  calc
    _ ≤ (L-d)*H (x*a) := ht
    _ = (q*c) * (K * H (x*a)) := by rw [← hK]; ring
    _ ≤ (q*c)* H (x*b) := mul_le_mul_of_nonneg_left hxsep hqc.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmass hq.le

/-- Integrating a uniformly bounded error against a nonnegative weight. -/
theorem weighted_integral_error_le {F W : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b)) (hW : ContinuousOn W (Icc a b))
    (hWn : ∀ t ∈ Icc a b, 0 ≤ W t)
    (hC : ∀ t ∈ Icc a b, |F t - 1| ≤ C) :
    |∫ t in a..b, (F t-1)*W t| ≤ C * ∫ t in a..b, W t := by
  have hc : ContinuousOn (fun t => (F t - 1)*W t) (Icc a b) :=
    (hF.sub continuousOn_const).mul hW
  calc
    _ ≤ ∫ t in a..b, |(F t-1)*W t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, C*W t := by
      apply intervalIntegral.integral_mono_on hab (hc.abs.intervalIntegrable_of_Icc hab)
        ((continuousOn_const.mul hW).intervalIntegrable_of_Icc hab)
      intro t ht
      rw [abs_mul, abs_of_nonneg (hWn t ht)]
      exact mul_le_mul_of_nonneg_right (hC t ht) (hWn t ht)
    _ = _ := intervalIntegral.integral_const_mul C W

/-- Under the profile and radius hypotheses of peak_tail_small, a bounded continuous
observable tending uniformly to one near the maximum has weighted average tending to one.
The observable may depend on the dilation. -/
theorem peak_weighted_average {H R : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hc : Continuous H) (hD : ∀ s > 0, DifferentiableAt ℝ H s)
    (hp : ∀ s ≥ 0, 0 < H s) (hm : MonotoneOn H (Ici 0))
    (hg : ∀ᶠ s in atTop, H s / 2 ≤ deriv H s)
    (hr : Continuous R) (hrn : ∀ t ∈ Icc 0 L, 0 ≤ R t)
    (hmax : ∀ t ∈ Ioc 0 L, R t < R 0)
    (hFc : ∀ x > 0, ContinuousOn (F x) (Icc 0 L))
    (hFb : ∃ C : ℝ, ∀ x > 0, ∀ t ∈ Icc 0 L, |F x t - 1| ≤ C)
    (hF0 : ∀ ε > 0, ∃ d > 0, ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc 0 d, |F x t - 1| ≤ ε) :
    Tendsto (fun x => (∫ t in (0:ℝ)..L, F x t * H (x*R t)) /
      (∫ t in (0:ℝ)..L, H (x*R t))) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := hFb
  let B := max C 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr0,hrF⟩ := hF0 (ε/4) (by linarith)
  let d := min r L
  have hd : 0 < d := lt_min hr0 hL
  have hdL : d ≤ L := min_le_right _ _
  let q := (ε/4)/B
  have hq : 0 < q := div_pos (by linarith) hB
  have hBq : B*q = ε/4 := by dsimp [q]; field_simp
  filter_upwards [eventually_gt_atTop (0:ℝ), hrF,
    peak_tail_small hd hdL hc hD hp hm hg hr hrn hmax hq] with x hx hxF hxTail
  let W := fun t => H (x*R t)
  have hcW : Continuous W := hc.comp (continuous_const.mul hr)
  have hnW : ∀ t ∈ Icc 0 L, 0 < W t := fun t ht => hp _ (mul_nonneg hx.le (hrn t ht))
  have hiW := hcW.intervalIntegrable (μ := volume) 0 L
  have hWpos : 0 < ∫ t in (0:ℝ)..L, W t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hiW (fun t ht => hnW t ⟨ht.1.le,ht.2.le⟩) hL
  have hnear : Icc 0 d ⊆ Icc 0 L := Icc_subset_Icc_right hdL
  have hfar : Icc d L ⊆ Icc 0 L := Icc_subset_Icc_left hd.le
  let E := fun t => (F x t - 1)*W t
  have hcE : ContinuousOn E (Icc 0 L) := ((hFc x hx).sub continuousOn_const).mul hcW.continuousOn
  have he1 := weighted_integral_error_le hd.le ((hFc x hx).mono hnear) hcW.continuousOn
    (fun t ht => (hnW t (hnear ht)).le)
    (fun t ht => hxF t ⟨ht.1,ht.2.trans (min_le_left _ _)⟩)
  have he2 := weighted_integral_error_le hdL ((hFc x hx).mono hfar) hcW.continuousOn
    (fun t ht => (hnW t (hfar ht)).le)
    (fun t ht => (hC x hx t (hfar ht)).trans (le_max_left C 1))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcE.mono hnear).intervalIntegrable_of_Icc hd.le)
    ((hcE.mono hfar).intervalIntegrable_of_Icc hdL)
  have hwSplit := intervalIntegral.integral_add_adjacent_intervals
    (hcW.intervalIntegrable 0 d (μ := volume)) (hcW.intervalIntegrable d L)
  have hfarN := intervalIntegral.integral_nonneg (μ := volume) hdL
    (fun t ht => (hnW t (hfar ht)).le)
  have hpart : (∫ t in (0:ℝ)..d, W t) ≤ ∫ t in (0:ℝ)..L, W t := by linarith
  have herror : |∫ t in (0:ℝ)..L, E t| ≤ (ε/2) * ∫ t in (0:ℝ)..L, W t := by
    rw [← hsplit]
    calc
      _ ≤ |∫ t in (0:ℝ)..d, E t| + |∫ t in d..L, E t| := abs_add_le _ _
      _ ≤ (ε/4)*(∫ t in (0:ℝ)..d, W t) + B*(∫ t in d..L, W t) :=
        add_le_add he1 he2
      _ ≤ (ε/4)*(∫ t in (0:ℝ)..L, W t) + B*(q*∫ t in (0:ℝ)..L, W t) :=
        add_le_add (mul_le_mul_of_nonneg_left hpart (by linarith))
          (mul_le_mul_of_nonneg_left hxTail hB.le)
      _ = _ := by rw [← mul_assoc B q, hBq]; ring
  have hid : (∫ t in (0:ℝ)..L, E t) =
      (∫ t in (0:ℝ)..L, F x t * W t) - ∫ t in (0:ℝ)..L, W t := by
    rw [← intervalIntegral.integral_sub (f := fun t => F x t * W t)
      (((hFc x hx).mul hcW.continuousOn).intervalIntegrable_of_Icc hL.le) hiW]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [E]
    ring
  change dist ((∫ t in (0:ℝ)..L, F x t * W t) / (∫ t in (0:ℝ)..L, W t)) 1 < ε
  rw [Real.dist_eq, div_sub_one hWpos.ne', abs_div, abs_of_pos hWpos, ← hid, div_lt_iff₀ hWpos]
  exact herror.trans_lt (mul_lt_mul_of_pos_right (by linarith) hWpos)

/-- Positivity of the weighted numerator follows once its normalized
average approaches one and the normalizing mass is positive. -/
theorem eventually_pos_of_normalized_average {N D : ℝ → ℝ}
    (hD : ∀ᶠ x in atTop, 0 < D x)
    (h : Tendsto (fun x => N x / D x) atTop (𝓝 1)) :
    ∀ᶠ x in atTop, 0 < N x := by
  filter_upwards [hD, h.eventually_const_lt zero_lt_one] with x hx hNx
  simpa [hx.ne'] using mul_pos hNx hx

theorem two_flavour_peak_average {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {F : ℝ → ℝ → ℝ}
    (hFc : ∀ x > 0, ContinuousOn (F x) (Icc 0 π))
    (hFb : ∃ K : ℝ, ∀ x > 0, ∀ t ∈ Icc 0 π, |F x t| ≤ K)
    (hF0 : Tendsto (fun z : ℝ × ℝ => F z.1 z.2) (atTop ×ˢ 𝓝 0) (𝓝 1)) :
    Tendsto (fun x => (∫ t in (0:ℝ)..π, F x t * weight x a b t) /
      (∫ t in (0:ℝ)..π, weight x a b t)) atTop (𝓝 1) := by
  have hc : ContDiff ℝ 1 radial := profile_contDiff.comp
    (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => s^2))
  have hm : MonotoneOn radial (Ici 0) := by
    intro s hs t _ hst
    exact profile_monotone (show s^2 ∈ Ici (0:ℝ) from sq_nonneg s) (show t^2 ∈ Ici (0:ℝ) from sq_nonneg t) (pow_le_pow_left₀ hs hst 2)
  have hg : ∀ᶠ s in atTop, radial s / 2 ≤ deriv radial s := by
    filter_upwards [radial_log_slope.eventually_const_le (by norm_num : (1:ℝ)/2 < 1)] with s h
    have H := (le_div_iff₀ (profile_pos (sq_nonneg s))).mp h
    change profile (s^2) / 2 ≤ deriv radial s
    linarith only [H]
  obtain ⟨K,hK⟩ := hFb
  have hB : ∀ x > 0, ∀ t ∈ Icc 0 π, |F x t - 1| ≤ K+1 := by
    intro x hx t ht
    calc
      _ ≤ |F x t| + |(1:ℝ)| := abs_sub _ _
      _ ≤ _ := by simpa using hK x hx t ht
  simpa only [radial_weight] using peak_weighted_average Real.pi_pos
    hc.continuous (fun s _ => hc.differentiable (by decide) s)
    (fun s _ => profile_pos (sq_nonneg s)) hm hg (radius_cont a b)
    (fun t _ => Real.sqrt_nonneg _) (radius_peak ha hb).2 hFc ⟨K+1,hB⟩ (uniform_at_peak hF0)

/-- For positive masses and a fixed integer Fourier index the sector is eventually positive. Its
first-mass logarithmic derivative, divided by the volume parameter, tends to one. -/
theorem fixed_sector_mass_limit (n : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ᶠ x in atTop, 0 < sector n x a b) ∧
    Tendsto (fun x => deriv (fun u => log (sector n x u b)) a / x) atTop (𝓝 1) := by
  let c := fun t : ℝ => cos ((n:ℝ)*t)
  let W := fun x => ∫ t in (0:ℝ)..π, weight x a b t
  let N := fun x => ∫ t in (0:ℝ)..π, c t * weight x a b t
  let M := fun x => ∫ t in (0:ℝ)..π, (c t * massFactor x a b t) * weight x a b t
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hc1 : Tendsto (fun z : ℝ × ℝ => c z.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
    simpa [c,Function.comp_def] using (hc.tendsto 0).comp
      (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 0))
  have hN : Tendsto (fun x => N x / W x) atTop (𝓝 1) :=
    two_flavour_peak_average ha hb (F := fun _ t => c t) (fun _ _ => hc.continuousOn)
      ⟨1,fun _ _ t _ => abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩⟩ hc1
  obtain ⟨K,hK,hB⟩ := massFactor_bound a b
  have hM : Tendsto (fun x => M x / W x) atTop (𝓝 1) := by
    apply two_flavour_peak_average ha hb (F := fun x t => c t * massFactor x a b t)
      (fun x _ => (hc.mul (massFactor_continuous x a b)).continuousOn)
    · refine ⟨K,fun x hx t _ => ?_⟩
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
        (abs_nonneg _)).trans (by simpa using hB x hx t)
    · simpa only [one_mul] using hc1.mul (massFactor_joint ha hb)
  have hWp (x : ℝ) : 0 < W x := by
    have hcW : Continuous (weight x a b) := by
      unfold weight radSq
      have hp := profile_contDiff.continuous
      fun_prop
    exact intervalIntegral.intervalIntegral_pos_of_pos (hcW.intervalIntegrable _ _)
      (fun t => profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg a b t))) Real.pi_pos
  have hNp := eventually_pos_of_normalized_average (Eventually.of_forall hWp) hN
  have hsector : ∀ᶠ x in atTop, 0 < sector n x a b :=
    hNp.mono fun x hx => div_pos hx Real.pi_pos
  refine ⟨hsector, ?_⟩
  have hratio : Tendsto (fun x => (M x / W x) / (N x / W x)) atTop (𝓝 1) := by
    simpa only [Pi.div_def,div_one] using hM.div hN one_ne_zero
  apply hratio.congr'
  filter_upwards [hsector, eventually_gt_atTop (0:ℝ), hNp] with x hx hx0 hxN
  have hder := ((sector_mass_derivative n x a b).log hx.ne').deriv
  have he : (∫ t in (0:ℝ)..π, cos ((n:ℝ)*t) * weight x a b t * massFactor x a b t) = M x := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [c]
    ring
  rw [hder, he]
  change M x / W x / (N x / W x) = x * M x / π / (N x / π) / x
  field_simp [hx0.ne', (hWp x).ne', hxN.ne', Real.pi_ne_zero]

/-- Cosine moment of the angular mass polynomial to power `j`. -/
def angularMoment (m j : ℕ) (a b : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..Real.pi, Real.cos ((m:ℝ)*t) * radSq a b t ^ j) / Real.pi

theorem angularMoment_recurrence (m j : ℕ) (a b : ℝ) :
    angularMoment (m+1) (j+1) a b =
    (a^2+b^2) * angularMoment (m+1) j a b +
    (a*b) * angularMoment m j a b + (a*b) * angularMoment (m+2) j a b := by
  let f (k : ℕ) (t : ℝ) := Real.cos ((k:ℝ)*t) * radSq a b t ^ j
  have hf (k : ℕ) : Continuous (f k) := by dsimp [f,radSq]; fun_prop
  have H (t : ℝ) : Real.cos (((m+1:ℕ):ℝ)*t) * radSq a b t ^ (j+1) =
      (a^2+b^2) * f (m+1) t + (a*b) * f m t + (a*b) * f (m+2) t := by
    have hc := Real.cos_add_cos (((m:ℝ)+2)*t) ((m:ℝ)*t)
    rw [show (((m:ℝ)+2)*t+(m:ℝ)*t)/2 = ((m:ℝ)+1)*t by ring,
      show (((m:ℝ)+2)*t-(m:ℝ)*t)/2 = t by ring] at hc
    dsimp [f]
    push_cast
    rw [pow_succ]
    unfold radSq
    linear_combination -(a*b*(a^2+b^2+2*a*b*Real.cos t)^j) * hc
  unfold angularMoment
  simp_rw [H]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add]
  · simp_rw [intervalIntegral.integral_const_mul]
    dsimp [f]
    ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

theorem angularMoment_base (m : ℕ) (a b : ℝ) :
    angularMoment m 0 a b = if m = 0 then 1 else 0 := by
  unfold angularMoment
  split_ifs with h
  · simp [h, Real.pi_ne_zero]
  · simp only [pow_zero,mul_one]
    rw [intervalIntegral.integral_comp_mul_left Real.cos (Nat.cast_ne_zero.mpr h)]
    simp [integral_cos]

/-- A polynomial of degree `j` in the cosine has no Fourier modes above `j`.
Its outermost mode is supplied by the successive first harmonics. -/
theorem angularMoment_boundary (j : ℕ) (a b : ℝ) :
    (∀ m : ℕ, j < m → angularMoment m j a b = 0) ∧
    angularMoment j j a b = (a*b)^j := by
  induction j with
  | zero =>
    exact ⟨fun m hm => by simp [angularMoment_base, hm.ne'], by simp [angularMoment_base]⟩
  | succ j ih =>
    constructor
    · intro m hm
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [angularMoment_recurrence, ih.1 (m+1) (by omega), ih.1 m (by omega),
        ih.1 (m+2) (by omega)]
      ring
    · rw [angularMoment_recurrence, ih.1 (j+1) (by omega), ih.2, ih.1 (j+2) (by omega),
        pow_succ]
      ring

/-- The absolutely convergent tail of the order-one profile after extracting its first
`m` powers. -/
def profileTail (m : ℕ) (y : ℝ) : ℝ :=
  ∑' j : ℕ, besselCoeff (1/2) 1 (j+m) * y ^ j

@[fun_prop] theorem continuous_profileTail (m : ℕ) : Continuous (profileTail m) := by
  rw [continuous_iff_continuousAt]
  intro y
  let R := |y|+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg y]
  have hS := (summable_nat_add_iff m).2 (summable_besselCoeff_mul (1/2) 1 R).norm
  have hc : ContinuousOn (profileTail m) (Ioo (-R) R) := by
    apply continuousOn_tsum (fun j => (show Continuous (fun z : ℝ =>
      besselCoeff (1/2) 1 (j+m) * z^j) by fun_prop).continuousOn) hS
    intro j z hz
    simp only [norm_mul, norm_pow, Real.norm_of_nonneg (by linarith : 0 ≤ R)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖z‖^j ≤ R^j := pow_le_pow_left₀ (norm_nonneg _) (abs_le.mpr ⟨hz.1.le, hz.2.le⟩) j
      _ ≤ R^(j+m) := pow_le_pow_right₀ hR (by omega)
  apply hc.continuousAt (Ioo_mem_nhds _ _)
  · dsimp [R]; linarith [neg_abs_le y]
  · dsimp [R]; linarith [le_abs_self y]

theorem profileTail_zero (m : ℕ) : profileTail m 0 = besselCoeff (1/2) 1 m := by
  rw [profileTail, tsum_eq_single 0 (fun j hj => by simp [hj])]
  simp

theorem profile_split (m : ℕ) (y : ℝ) : profile y =
    (∑ j ∈ Finset.range m, besselCoeff (1/2) 1 j * y^j) + y^m * profileTail m y := by
  rw [profile, besselF, ← (summable_besselCoeff_mul (1/2) 1 y).sum_add_tsum_nat_add m,
    profileTail, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [pow_add]
  ring

/-- Continuous factor after extracting x^(2m) from sector m. -/
def scaledSector (m : ℕ) (x a b : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..Real.pi, Real.cos ((m:ℝ)*t) * radSq a b t ^ m *
    profileTail m (x^2 * radSq a b t)) / Real.pi

theorem continuous_scaledSector (m : ℕ) (a b : ℝ) :
    Continuous (fun x => scaledSector m x a b) := by
  unfold scaledSector
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry radSq
  fun_prop

theorem sector_natCast_factor (m : ℕ) (x a b : ℝ) :
    sector (m:ℤ) x a b = x^(2*m) * scaledSector m x a b := by
  let f (j : ℕ) (t : ℝ) := (besselCoeff (1/2) 1 j * (x^2)^j) *
    (Real.cos ((m:ℝ)*t) * radSq a b t^j)
  let g (t : ℝ) := Real.cos ((m:ℝ)*t) * radSq a b t ^ m * profileTail m (x^2 * radSq a b t)
  have hf (j : ℕ) : Continuous (f j) := by dsimp [f,radSq]; fun_prop
  have hg : Continuous g := by
    dsimp [g,radSq]
    exact (by fun_prop : Continuous (fun t : ℝ => Real.cos ((m:ℝ)*t) *
      (a^2+b^2+2*a*b*Real.cos t)^m)).mul ((continuous_profileTail m).comp (by fun_prop))
  have hs (t : ℝ) : Real.cos ((m:ℝ)*t) * weight x a b t =
      (∑ j ∈ Finset.range m, f j t) + x^(2*m)* g t := by
    rw [weight, profile_split m, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      dsimp [f]
      rw [mul_pow]
      ring
    · dsimp [g]
      rw [mul_pow, pow_mul]
      ring
  have hterm (j : ℕ) (hj : j ∈ Finset.range m) : (∫ t in (0:ℝ)..Real.pi, f j t) = 0 := by
    have H := (angularMoment_boundary j a b).1 m (Finset.mem_range.mp hj)
    unfold angularMoment at H
    rw [div_eq_zero_iff] at H
    have hz := H.resolve_right Real.pi_ne_zero
    dsimp [f]
    rw [intervalIntegral.integral_const_mul, hz, mul_zero]
  unfold sector
  push_cast
  simp_rw [hs]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _),
    Finset.sum_eq_zero hterm, zero_add, intervalIntegral.integral_const_mul]
  · unfold scaledSector
    dsimp [g]
    ring
  · exact (continuous_finsetSum _ (fun j _ => hf j)).intervalIntegrable _ _
  · exact (continuous_const.mul hg).intervalIntegrable _ _

theorem scaledSector_zero (m : ℕ) (a b : ℝ) :
    scaledSector m 0 a b = besselCoeff (1/2) 1 m * (a*b)^m := by
  unfold scaledSector
  simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, profileTail_zero]
  rw [intervalIntegral.integral_mul_const, ← (angularMoment_boundary m a b).2]
  unfold angularMoment
  ring

theorem sector_natAbs_eq (n : ℤ) (x a b : ℝ) :
    sector n x a b = sector (n.natAbs:ℤ) x a b := by
  rcases Int.natAbs_eq n with h|h
  · rw [← h]
  · rw [h]
    simp [sector, Int.natAbs_neg, neg_mul]

/-- All signed sectors of the normalized, even two-flavour weight have this
right-hand small-volume limit, including both mass axes and sector zero. -/
theorem tendsto_sector_ratio_small (n : ℤ) (a b : ℝ) :
    Tendsto (fun x : ℝ => (sector n x a b / sector 0 x a b) / x^(2*n.natAbs)) (𝓝[>] 0)
      (𝓝 ((a*b/4)^n.natAbs / ((n.natAbs.factorial:ℝ) * ((n.natAbs+1).factorial:ℝ)))) := by
  let m := n.natAbs
  have hz : scaledSector 0 0 a b = 1/2 := by norm_num [scaledSector_zero,besselCoeff]
  have hs := ((continuous_scaledSector m a b).tendsto 0).div
    ((continuous_scaledSector 0 a b).tendsto 0) (by rw [hz]; norm_num)
  have hv : scaledSector m 0 a b / scaledSector 0 0 a b =
      (a*b/4)^m / ((m.factorial:ℝ)*((m+1).factorial:ℝ)) := by
    rw [hz, scaledSector_zero, besselCoeff, Nat.add_comm 1 m, pow_add, pow_mul, div_pow]
    norm_num
    ring
  rw [hv] at hs
  refine (hs.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall ?_)
  intro x (hx : 0 < x)
  change scaledSector m x a b / scaledSector 0 x a b =
    sector n x a b / sector 0 x a b / x^(2*n.natAbs)
  rw [sector_natAbs_eq n, sector_natCast_factor,
    show sector 0 x a b = scaledSector 0 x a b by simpa using sector_natCast_factor 0 x a b]
  dsimp [m]
  field_simp [hx.ne']

theorem weight_two_pi_periodic (x a b : ℝ) : Function.Periodic (weight x a b) (2*π) := by
  intro t
  simp [weight,radSq]

theorem weight_even (x a b t : ℝ) : weight x a b (-t) = weight x a b t := by
  simp [weight,radSq]

theorem angularMoment_nonneg (m j : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ angularMoment m j a b := by
  induction j generalizing m with
  | zero => rw [angularMoment_base]; split_ifs <;> norm_num
  | succ j ih =>
    cases m with
    | zero =>
      unfold angularMoment
      apply div_nonneg _ Real.pi_pos.le
      apply intervalIntegral.integral_nonneg Real.pi_pos.le
      intro t ht
      simpa using pow_nonneg (radSq_nonneg a b t) (j+1)
    | succ m =>
      rw [angularMoment_recurrence]
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (ih _))
        (mul_nonneg (mul_nonneg ha hb) (ih _))) (mul_nonneg (mul_nonneg ha hb) (ih _))

/-- The sector expansion is absolutely convergent at all finite volumes for
nonnegative masses. -/
theorem sector_hasSum (m : ℕ) (x : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    HasSum (fun j : ℕ => besselCoeff (1/2) 1 j * (x^2)^j * angularMoment m j a b)
      (sector (m:ℤ) x a b) := by
  let c := besselCoeff (1/2) 1
  let R := x^2 * (a+b)^2
  let F (j : ℕ) (t : ℝ) := Real.cos ((m:ℝ)*t) * (c j * (x^2*radSq a b t)^j)
  have hc (j : ℕ) : 0 ≤ c j := by dsimp [c,besselCoeff]; positivity
  have hF (j : ℕ) : Continuous (F j) := by unfold F radSq; fun_prop
  have hB (j : ℕ) (t : ℝ) : ‖F j t‖ ≤ c j * R^j := by
    have hr := radSq_nonneg a b t
    have hl : radSq a b t ≤ (a+b)^2 := by
      unfold radSq; nlinarith [mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr (Real.cos_le_one t))]
    unfold F
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hc _),
      abs_of_nonneg (sq_nonneg x), abs_of_nonneg hr]
    calc _ ≤ 1 * (c j * (x^2 * radSq a b t)^j) := by
            exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (mul_nonneg (hc j) (pow_nonneg (mul_nonneg (sq_nonneg x) hr) j))
         _ ≤ _ := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (sq_nonneg x) hr)
              (mul_le_mul_of_nonneg_left hl (sq_nonneg x)) j) (hc j)
  have H := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := (0:ℝ)) (b := π) (f := fun t => Real.cos ((m:ℝ)*t)*weight x a b t)
    (fun j _ => c j * R^j) (fun j => (hF j).aestronglyMeasurable)
    (fun j => Eventually.of_forall (fun t _ => hB j t))
    (Eventually.of_forall (fun _ _ => summable_besselCoeff_mul (1/2) 1 R))
    (intervalIntegrable_const) (Eventually.of_forall (fun t _ =>
      ((summable_besselCoeff_mul (1/2) 1 (x^2*radSq a b t)).hasSum.mul_left (Real.cos ((m:ℝ)*t)))))
  convert H.div_const π using 1
  · funext j
    have hf (t : ℝ) : F j t = (c j * (x^2)^j) * (Real.cos ((m:ℝ)*t) * radSq a b t^j) := by
      dsimp [F]; rw [mul_pow]; ring
    simp_rw [hf]
    rw [intervalIntegral.integral_const_mul,angularMoment]
    dsimp [c]
    ring
  · simp [sector]

/-- Every signed sector has strictly positive weight at positive finite volume
when both masses are positive. -/
theorem sector_pos (n : ℤ) {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hb : 0 < b) :
    0 < sector n x a b := by
  rw [sector_natAbs_eq n]
  let m := n.natAbs
  have H := sector_hasSum m x ha.le hb.le
  rw [← H.tsum_eq]
  apply H.summable.tsum_pos (i := m)
  · intro j
    exact mul_nonneg (mul_nonneg (by unfold besselCoeff; positivity) (by positivity))
      (angularMoment_nonneg m j ha.le hb.le)
  · rw [(angularMoment_boundary m a b).2]
    unfold besselCoeff
    positivity

/-- On the symmetric period, one integration by parts and Parseval applied
to the derivative give absolute summability of the Fourier coefficients. -/
theorem c1_coefficients_summable {f : ℝ → ℂ} (hd : ContDiff ℝ 1 f)
    (he : f π = f (-π)) :
    Summable (fourierCoeffOn (show -π < π by linarith [Real.pi_pos]) f) := by
  let hπ : -π < π := by linarith [Real.pi_pos]
  let d := deriv f
  have hc : Continuous d := hd.continuous_deriv le_rfl
  have hL2 := (hasSum_sq_fourierCoeffOn hπ
    ((memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 (hc.norm.pow 2).integrableOn_Ioc)).summable
  have hS := hL2.add ((Real.summable_one_div_int_pow (p := 2)).mpr (by decide))
  apply Summable.of_norm_bounded_eventually hS
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  have H := fourierCoeffOn_of_hasDerivAt hπ hn
    (fun t _ => (hd.differentiable (by decide) t).hasDerivAt) (hc.intervalIntegrable _ _)
  rw [he, sub_self, mul_zero, zero_sub] at H
  have H' : fourierCoeffOn hπ f n = (fourierCoeffOn hπ d n) / (Complex.I * n) := by
    rw [H]
    push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, (Int.cast_ne_zero.mpr hn : (n:ℂ) ≠ 0)]
    ring
  change ‖fourierCoeffOn hπ f n‖ ≤ ‖fourierCoeffOn hπ d n‖^2 + 1/(n:ℝ)^2
  rw [H', norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  have heq : 1/(n:ℝ)^2 = (|(n:ℝ)|⁻¹)^2 := by rw [inv_pow, sq_abs, one_div]
  rw [heq, div_eq_mul_inv]
  nlinarith [sq_nonneg (‖fourierCoeffOn hπ d n‖ - |(n:ℝ)|⁻¹),
    sq_nonneg ‖fourierCoeffOn hπ d n‖, sq_nonneg (|(n:ℝ)|⁻¹)]

/-- The cosine-normalized coefficient of a real even function is its complex
Fourier coefficient on the symmetric period. -/
theorem even_cosine_coefficient {g : ℝ → ℝ} (hc : Continuous g) (he : ∀ t, g (-t) = g t)
    (n : ℤ) :
    fourierCoeffOn (show -π < π by linarith [Real.pi_pos]) (fun t => (g t : ℂ)) n =
      (((∫ t in (0:ℝ)..π, cos ((n:ℝ)*t) * g t)/π : ℝ) : ℂ) := by
  let f (t : ℝ) := Complex.exp (-((n:ℂ)*t)*Complex.I) * (g t : ℂ)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hp (t : ℝ) : f (-t) + f t = (2:ℂ) * (Real.cos ((n:ℝ)*t) * g t : ℝ) := by
    dsimp [f]
    rw [he, ← add_mul]
    push_cast
    rw [show -(↑n * -(t:ℂ)) = (n:ℂ)*t by ring, ← neg_mul, Complex.cos]
    ring
  have hi : (∫ t in -π..π, f t) =
      (2:ℂ) * ((∫ t in (0:ℝ)..π, Real.cos ((n:ℝ)*t) * g t : ℝ):ℂ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) 0)
      (hf.intervalIntegrable 0 π)]
    have hn := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π) f
    rw [neg_zero] at hn
    rw [← hn, ← intervalIntegral.integral_add (f := fun t => f (-t)) ((hf.comp continuous_neg).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]
    simp_rw [hp]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal]
  rw [fourierCoeffOn_eq_integral]
  have h (t : ℝ) : fourier (-n) (t : AddCircle (π - -π)) =
      Complex.exp (-((n:ℂ)*t)*Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  simp_rw [h,smul_eq_mul]
  change (1/(π - -π)) • (∫ t in -π..π, f t) = _
  rw [hi, Complex.real_smul]
  push_cast
  ring

/-- Absolute Fourier reconstruction for an even C¹ periodic weight. -/
theorem even_fourier_hasSum {g : ℝ → ℝ} (hd : ContDiff ℝ 1 g) (he : ∀ t, g (-t) = g t)
    (hp : Function.Periodic g (2*π)) (t : ℝ) :
    HasSum (fun n : ℤ => (((∫ u in (0:ℝ)..π, cos ((n:ℝ)*u)*g u)/π : ℝ) : ℂ) * Complex.exp (((n:ℂ)*t)*Complex.I))
      (g t : ℂ) := by
  let P := π - -π
  have hP : P = 2*π := by dsimp [P]; ring
  let : Fact (0 < P) := ⟨by rw [hP]; positivity⟩
  let w (s : ℝ) : ℂ := g s
  have hper : Function.Periodic w P := by
    intro s
    exact congrArg Complex.ofReal (hP ▸ hp s)
  let f : C(AddCircle P, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp hd.continuous)⟩
  have hlift : (f : AddCircle P → ℂ) = AddCircle.liftIoc P (-π) w := by
    funext z
    change hper.lift z = w (AddCircle.equivIoc P (-π) z)
    rw [← hper.lift_coe, AddCircle.coe_equivIoc]
  have hcoef (n : ℤ) : fourierCoeff f n =
      fourierCoeffOn (show -π < π by linarith [Real.pi_pos]) w n := by
    rw [hlift]; rfl
  have hc : ContDiff ℝ 1 w := Complex.ofRealCLM.contDiff.comp hd
  have hs := c1_coefficients_summable hc (congrArg Complex.ofReal (he π).symm)
  have H := has_pointwise_sum_fourier_series_of_summable (f := f)
    (hs.congr fun n => (hcoef n).symm) (t : AddCircle P)
  have hm (n : ℤ) : fourier n (t : AddCircle P) = Complex.exp (((n:ℂ)*t)*Complex.I) := by
    rw [fourier_coe_apply]; congr 1; dsimp [P]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  have hval : f (t : AddCircle P) = w t := hper.lift_coe t
  simpa only [smul_eq_mul,hcoef,even_cosine_coefficient hd.continuous he,hm,hval,w] using H

theorem even_cosine_hasSum {g : ℝ → ℝ} (hd : ContDiff ℝ 1 g) (he : ∀ t, g (-t) = g t)
    (hp : Function.Periodic g (2*π)) (t : ℝ) :
    HasSum (fun n : ℤ => ((∫ u in (0:ℝ)..π, cos ((n:ℝ)*u)*g u)/π) * cos ((n:ℝ)*t))
      (g t) := by
  have H := Complex.hasSum_re (even_fourier_hasSum hd he hp t)
  simpa only [Complex.re_ofReal_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using H

/-- Identification with Mathlib's Fourier coefficient on the symmetric period. -/
theorem sector_eq_fourierCoeffOn (n : ℤ) (x a b : ℝ) :
    (sector n x a b : ℂ) =
      fourierCoeffOn (show -π < π by linarith [Real.pi_pos]) (fun t => (weight x a b t : ℂ)) n := by
  have hc : Continuous (weight x a b) := by
    unfold weight radSq
    have := profile_contDiff.continuous
    fun_prop
  exact (even_cosine_coefficient hc (weight_even x a b) n).symm

/-- At each finite volume the two-flavour weight is the pointwise Fourier
sum over all signed sectors. -/
theorem sector_reconstruction (x a b t : ℝ) :
    HasSum (fun n : ℤ => (sector n x a b : ℂ) * Complex.exp (((n:ℂ)*t)*Complex.I))
      (weight x a b t : ℂ)  := by
  have hw : ContDiff ℝ 1 (weight x a b) := by
    unfold weight radSq
    exact profile_contDiff.comp (by fun_prop)
  exact even_fourier_hasSum hw (weight_even x a b) (weight_two_pi_periodic x a b) t

/-- Summing all signed sectors at finite volume and then differentiating the
logarithm in the first mass gives the fixed-angle insertion. -/
theorem mass_response_of_summed_sectors (x a b t : ℝ) :
    deriv (fun u => log (∑' n : ℤ, (sector n x u b : ℂ) *
      Complex.exp (((n:ℂ)*t)*Complex.I)).re) a =
    deriv (fun u => log (weight x u b t)) a := by
  simp_rw [fun u => (sector_reconstruction x u b t).tsum_eq, Complex.ofReal_re]

/-- At fixed volume the sector mass insertions themselves sum absolutely and
recover the derivative of the angular weight. -/
theorem sector_mass_reconstruction (x a b t : ℝ) :
    HasSum (fun n : ℤ => deriv (fun u => sector n x u b) a * cos ((n:ℝ)*t))
      (deriv (fun u => weight x u b t) a) := by
  let g (s : ℝ) := deriv profile (x^2 * radSq a b s) * (x^2 * (2*(a+b*cos s)))
  have hp2 : ContDiff ℝ (1+1) profile :=
    contDiff_iff_contDiffAt.mpr fun y => (profile_analyticAt y).contDiffAt
  have hc : ContDiff ℝ 1 g := by
    have hc' := hp2.deriv'
    dsimp [g,radSq]
    fun_prop
  have he (s : ℝ) : g (-s) = g s := by simp [g,radSq]
  have hper : Function.Periodic g (2*π) := fun s => by simp [g,radSq]
  have hg (s : ℝ) : deriv (fun u => weight x u b s) a = g s := by
    have h := (radSq_mass_hasDerivAt a b s).const_mul (x^2)
    exact ((profile_contDiff.differentiable (by decide) _).hasDerivAt.comp a h).deriv
  have hcoef (n : ℤ) : deriv (fun u => sector n x u b) a =
      (∫ s in (0:ℝ)..π, cos ((n:ℝ)*s) * g s) / π := by
    rw [(sector_mass_derivative n x a b).deriv,
      ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    have hz : weight x a b s ≠ 0 :=
      (profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg a b s))).ne'
    dsimp [massFactor,g]
    field_simp [hz]
  simpa only [hcoef,hg] using even_cosine_hasSum hc he hper t

/-- For positive masses the removable locus is precisely equal masses and cos t = −1. -/
theorem radSq_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    radSq a b t = 0 ↔ a = b ∧ cos t = -1 := by
  have he : radSq a b t = (a-b)^2 + (2*a*b)*(1+cos t) := by unfold radSq; ring
  have hp : 0 < 2*a*b := by positivity
  have hn : 0 ≤ 1+cos t := by linarith [neg_one_le_cos t]
  rw [he]
  constructor
  · intro H
    have hu : (a-b)^2 = 0 := by nlinarith [mul_nonneg hp.le hn, sq_nonneg (a-b)]
    have hv : (2*a*b)*(1+cos t) = 0 := by linarith
    have hd := (mul_eq_zero.mp hv).resolve_left hp.ne'
    exact ⟨by nlinarith [sq_nonneg (a-b)], by linarith⟩
  · rintro ⟨rfl,h⟩
    simp [h]

/-- At the antipodal angle the fixed-angle mass response distinguishes the mass ordering. -/
theorem antipodal_mass_limit {a b : ℝ} (hab : a ≠ b) :
    Tendsto (fun x => deriv (fun u => log (weight x u b π)) a / x) atTop
      (𝓝 ((a-b)/|a-b|)) := by
  have h : radSq a b π = (a-b)^2 := by simp [radSq]; ring
  have hp : 0 < radSq a b π := h ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  simpa only [cos_pi, mul_neg_one, ← sub_eq_add_neg, h, Real.sqrt_sq_eq_abs] using fixed_angle_mass_limit hp

/-- For comparison the positive-activity gas, with Fourier weights I_n(2κx),
has its first term at power |n| and coefficient κ^|n|/|n|!. -/
theorem gas_small_sector_ratio (κ : ℝ) (n : ℤ) :
    Tendsto (fun x : ℝ => (besselI n (2*κ*x) / besselI 0 (2*κ*x)) / x^n.natAbs)
      (𝓝[>] 0) (𝓝 (κ^n.natAbs / (n.natAbs.factorial:ℝ))) := by
  have hsq : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝 0) := by
    have H := (continuous_pow 2 : Continuous (fun x : ℝ => x^2)).tendsto 0
    simpa using H.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hn := (besselF_hasDerivAt κ n.natAbs).continuousAt.tendsto.comp hsq
  have h0 := (besselF_hasDerivAt κ 0).continuousAt.tendsto.comp hsq
  have hz : besselF κ 0 0 = 1 := by simp [besselF_zero]
  have H := hn.div h0 (by rw [hz]; exact one_ne_zero)
  rw [hz,div_one,besselF_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := (show 0 < x from hx).ne'
  simp only [Pi.div_apply, Function.comp_def, bessel_ansatz_all, Int.natAbs_zero, pow_zero,one_mul]
  field_simp [hx']

/-- For positive masses and fixed index, both the Fourier coefficient and its scaled first-mass
derivative have the zero-sector coefficient as their leading term. -/
theorem sector_relative_limits (n : ℤ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => sector n x a b / sector 0 x a b) atTop (𝓝 1) ∧
    Tendsto (fun x => (deriv (fun u => sector n x u b) a / x) / sector 0 x a b)
      atTop (𝓝 1) := by
  let c := fun t : ℝ => cos ((n:ℝ)*t)
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hc1 : Tendsto (fun z : ℝ × ℝ => c z.2) (atTop ×ˢ 𝓝 0) (𝓝 1) := by
    simpa [c,Function.comp_def] using (hc.tendsto 0).comp
      (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 0))
  have h := two_flavour_peak_average ha hb (F := fun _ t => c t) (fun _ _ => hc.continuousOn)
    ⟨1,fun _ _ t _ => abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩⟩ hc1
  have hz : Tendsto (fun x => sector n x a b / sector 0 x a b) atTop (𝓝 1) := by
    apply h.congr
    intro x
    simp [sector,c,div_div_div_cancel_right₀,Real.pi_ne_zero]
  refine ⟨hz, ?_⟩
  obtain ⟨hn,hlim⟩ := fixed_sector_mass_limit n ha hb
  have hprod := hlim.mul hz
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hn] with x hx
  have hd := (sector_mass_derivative n x a b).differentiableAt
  rw [deriv.log hd hx.ne']
  field_simp [hx.ne']

/-- For positive masses a nonzero sum of the fixed weights ensures that the leading sector
contributions survive in the denominator of the finite-cutoff response. -/
theorem finite_sector_mass_limit {ι : Type*} (s : Finset ι) (n : ι → ℤ) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ᶠ x in atTop, ∑ i ∈ s, w i * sector (n i) x a b ≠ 0) ∧
    Tendsto (fun x => (∑ i ∈ s, w i * (deriv (fun u => sector (n i) x u b) a / x)) /
      (∑ i ∈ s, w i * sector (n i) x a b)) atTop (𝓝 1) := by
  let D := fun x => ∑ i ∈ s, w i * sector (n i) x a b
  let N := fun x => ∑ i ∈ s, w i * (deriv (fun u => sector (n i) x u b) a / x)
  have hs {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s,
      Tendsto (fun x => f i x / sector 0 x a b) atTop (𝓝 1)) :
      Tendsto (fun x => (∑ i ∈ s, w i * f i x) / sector 0 x a b) atTop (𝓝 (∑ i ∈ s, w i)) := by
    simp_rw [Finset.sum_div, mul_div_assoc]
    apply tendsto_finsetSum s
    intro i hi
    simpa only [mul_one] using (hf i hi).const_mul (w i)
  have hD : Tendsto (fun x => D x / sector 0 x a b) atTop (𝓝 (∑ i ∈ s, w i)) :=
    hs (fun i _ => (sector_relative_limits (n i) ha hb).1)
  have hN : Tendsto (fun x => N x / sector 0 x a b) atTop (𝓝 (∑ i ∈ s, w i)) :=
    hs (fun i _ => (sector_relative_limits (n i) ha hb).2)
  have hpos := (fixed_sector_mass_limit 0 ha hb).1
  refine ⟨(hD.eventually_ne hw).mono (fun x hx => (div_ne_zero_iff.mp hx).1), ?_⟩
  have hquot := hN.div hD hw
  rw [div_self hw] at hquot
  refine hquot.congr' ?_
  filter_upwards [hpos] with x hx
  exact div_div_div_cancel_right₀ hx.ne' (N x) (D x)

/-- The real Fourier phases of the symmetric cutoff from −k to k at π
have total weight (−1)^k. We enumerate these indices by j−k. -/
theorem symmetric_pi_phase_sum (k : ℕ) :
    (∑ j : Fin (2*k+1), cos (((j:ℕ):ℝ)*π - (k:ℝ)*π)) = (-1:ℝ)^k := by
  simp_rw [Real.cos_nat_mul_pi_sub, Real.cos_nat_mul_pi]
  rw [← Finset.sum_mul, Fin.sum_neg_one_pow]
  simp

/-- At equal positive masses and angle π each fixed symmetric cutoff has limiting mass
response one. The full finite-volume weight has identically zero first-mass response there. -/
theorem symmetric_pi_cutoff_contrast (k : ℕ) {a : ℝ} (ha : 0 < a) :
    let n := fun j : Fin (2*k+1) => ((j:ℕ):ℤ) - k
    let w := fun j : Fin (2*k+1) => cos (((j:ℕ):ℝ)*π - (k:ℝ)*π)
    (∀ᶠ x in atTop, ∑ j, w j * sector (n j) x a a ≠ 0) ∧
    Tendsto (fun x => (∑ j, w j * (deriv (fun u => sector (n j) x u a) a / x)) /
      (∑ j, w j * sector (n j) x a a)) atTop (𝓝 1) ∧
    ∀ x : ℝ, deriv (fun u => log (weight x u a π)) a / x = 0 := by
  dsimp only
  have hw : (∑ j : Fin (2*k+1), cos (((j:ℕ):ℝ)*π - (k:ℝ)*π)) ≠ 0 := by
    rw [symmetric_pi_phase_sum]
    exact pow_ne_zero _ (by norm_num)
  have H := finite_sector_mass_limit Finset.univ (fun j : Fin (2*k+1) => ((j:ℕ):ℤ)-k)
    _ hw ha ha
  exact ⟨H.1,H.2,fun x => by rw [(degenerate_pi_responses a x).2.1,zero_div]⟩

/-- Symmetric partial sum with integer indices from −k to k. -/
def symmetricSum (k : ℕ) (f : ℤ → ℝ) : ℝ :=
  ∑ j : Fin (2*k+1), f (((j:ℕ):ℤ)-k)

theorem symmetricSum_tendsto {f : ℤ → ℝ} {y : ℝ} (h : HasSum f y) :
    Tendsto (fun k => symmetricSum k f) atTop (𝓝 y) := by
  have H := h.comp (Finset.tendsto_Icc_neg (R := ℤ))
  apply H.congr
  intro k
  symm
  change (∑ j : Fin (2*k+1), f (((j:ℕ):ℤ)-k)) = ∑ n ∈ Finset.Icc (-(k:ℤ)) k, f n
  apply Finset.sum_bij (fun (j : Fin (2*k+1)) _ => ((j:ℕ):ℤ) - k)
  · intro j _
    rw [Finset.mem_Icc]
    have hj := j.isLt
    omega
  · intro i _ j _ he
    apply Fin.ext
    omega
  · intro z hz
    rw [Finset.mem_Icc] at hz
    let j : Fin (2*k+1) := ⟨(z+k).toNat, by omega⟩
    exact ⟨j,Finset.mem_univ _,by dsimp [j]; omega⟩
  · intro j _
    rfl

theorem sector_reconstruction_cos (x a b t : ℝ) :
    HasSum (fun n : ℤ => sector n x a b * cos ((n:ℝ)*t)) (weight x a b t) := by
  have H := Complex.hasSum_re (sector_reconstruction x a b t)
  simpa only [Complex.re_ofReal_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] using H

/-- Finite Fourier-cutoff mass response with the insertion and partition
function evaluated at the same volume and cutoff. -/
def cutoffMassResponse (k : ℕ) (x a b t : ℝ) : ℝ :=
  symmetricSum k (fun n => cos ((n:ℝ)*t) * (deriv (fun u => sector n x u b) a / x)) /
    symmetricSum k (fun n => cos ((n:ℝ)*t) * sector n x a b)

/-- Where the truncated partition function is nonzero, the finite-cutoff ratio equals
the scaled derivative of the logarithm of its absolute value (Mathlib’s real logarithm). -/
theorem cutoffMassResponse_eq_log_deriv (k : ℕ) (x a b t : ℝ)
    (h : symmetricSum k (fun n => cos ((n:ℝ)*t) * sector n x a b) ≠ 0) :
    cutoffMassResponse k x a b t =
      deriv (fun u => log (symmetricSum k (fun n => cos ((n:ℝ)*t) * sector n x u b))) a / x := by
  let n := fun j : Fin (2*k+1) => ((j:ℕ):ℤ)-k
  let c := fun j => cos (((n j):ℝ)*t)
  have hd (j : Fin (2*k+1)) : HasDerivAt (fun u => c j * sector (n j) x u b)
      (c j * deriv (fun u => sector (n j) x u b) a) a :=
    ((sector_mass_derivative (n j) x a b).differentiableAt.hasDerivAt).const_mul _
  have hs := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)).log h
  change (∑ j, c j * (deriv (fun u => sector (n j) x u b) a / x)) / (∑ j, c j * sector (n j) x a b) =
    deriv (fun u => log (∑ j, c j * sector (n j) x u b)) a / x
  rw [hs.deriv]
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  ring

/-- Taking the symmetric Fourier cutoff to infinity at finite volume gives
the fixed-angle logarithmic response. Positivity of the reconstructed weight
ensures the finite-cutoff denominator is eventually nonzero. -/
theorem cutoff_first_mass_response (x a b t : ℝ) :
    (∀ᶠ k in atTop, symmetricSum k (fun n => cos ((n:ℝ)*t) * sector n x a b) ≠ 0) ∧
    Tendsto (fun k => cutoffMassResponse k x a b t) atTop
      (𝓝 (deriv (fun u => log (weight x u b t)) a / x)) := by
  have hD := symmetricSum_tendsto (sector_reconstruction_cos x a b t)
  simp_rw [mul_comm (sector _ _ _ _)] at hD
  have hN := symmetricSum_tendsto ((sector_mass_reconstruction x a b t).mul_right x⁻¹)
  have he (n : ℤ) : (deriv (fun u => sector n x u b) a * cos ((n:ℝ)*t)) * x⁻¹ =
      cos ((n:ℝ)*t) * (deriv (fun u => sector n x u b) a / x) := by ring
  simp_rw [he] at hN
  have hp : 0 < weight x a b t := profile_pos (mul_nonneg (sq_nonneg x) (radSq_nonneg ..))
  refine ⟨hD.eventually_ne hp.ne', ?_⟩
  have hd : DifferentiableAt ℝ (fun u => weight x u b t) a := by
    unfold weight radSq
    have H := profile_contDiff.differentiable (by decide)
    fun_prop
  rw [deriv.log hd hp.ne']
  convert hN.div hD hp.ne' using 1
  congr 1
  ring

/-- At equal positive masses and angle π the two iterated limits of the
same cutoff response are one (volume first) and zero (cutoff first). -/
theorem iterated_mass_limits_differ {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ => limUnder atTop (fun x : ℝ => cutoffMassResponse k x a a π))
      atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => limUnder atTop (fun k : ℕ => cutoffMassResponse k x a a π))
      atTop (𝓝 0) := by
  constructor
  · apply (tendsto_const_nhds (x := (1:ℝ))).congr
    intro k
    symm
    apply Tendsto.limUnder_eq
    simpa only [cutoffMassResponse,symmetricSum,Int.cast_sub,Int.cast_natCast,sub_mul] using
      (symmetric_pi_cutoff_contrast k ha).2.1
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr
    intro x
    rw [(cutoff_first_mass_response x a a π).2.limUnder_eq, (degenerate_pi_responses a x).2.1,
      zero_div]

def fixed_sector_mass_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_216.fixed_sector_mass_limit"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 545, lineEnd := 553,
              latexLabel := some "correlation:function" }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def tendsto_sector_ratio_small_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_216.tendsto_sector_ratio_small"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 545, lineEnd := 553,
              latexLabel := some "correlation:function" }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def fixed_angle_mass_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_216.fixed_angle_mass_limit"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 545, lineEnd := 553,
              latexLabel := some "correlation:function" }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def fixed_angle_response_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_216.fixed_angle_response_limit"
  kind := .claim
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "reply_to_recents.tex", lineStart := 92, lineEnd := 92 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def symmetric_pi_cutoff_contrast_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_216.symmetric_pi_cutoff_contrast"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 545, lineEnd := 553,
              latexLabel := some "correlation:function" }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

def iterated_mass_limits_differ_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-07"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_216.iterated_mass_limits_differ"
  kind := .equation
  source := { inspireKey := "Ai:2024cnp", arxivEprint := "2404.16026v2",
              file := "cpconservation.tex", lineStart := 545, lineEnd := 553,
              latexLabel := some "correlation:function" }
  assumptions := ["Ai:2024cnp#ASSUMP-01", "Ai:2024cnp#ASSUMP-02"]
  validityLimits := ["Ai:2024cnp#LIMIT-01", "Ai:2024cnp#LIMIT-02", "Ai:2024cnp#LIMIT-03"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end
end LeanHEP.Topics.StrongCP.Extensions.T001_216
