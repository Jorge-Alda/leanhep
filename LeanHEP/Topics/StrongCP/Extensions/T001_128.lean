import LeanHEP.Topics.StrongCP.Extensions.T001_103
import LeanHEP.Topics.StrongCP.Extensions.T001_112
import LeanHEP.Topics.StrongCP.Extensions.T001_116

/-!
# Captured charge on a circle and the two-flavour vacuum near s = π

Ai:2024cnp, cpconservation.tex L606, and Ai:2025quf, clearingcomment.tex L203–209. This
continues T001-112 and T001-116.

* `capture`: the integral of a translated profile over a subset A of a circle, with its
  continuity, bounds and integral for an integrable profile. It is a captured fraction when the
  profile is nonnegative with integral 1. The non-periodicity results assume 0 < |A| < L.
* `kappa_nonneg_of_charFun`, `gas_moments_guarded`: the sign of the intensity κ.
* `integer_gas_comparison`, `capture_below_integer_gas`: comparison with the second
  moment per volume of the `T001_103` gas at zero phase, 2κ.
* `box_moment`, `circle_box_moment`, `circle_box_wraps`: the box profile with its factor 2κ.
* `equal_mass_canted`, `equal_mass_aligned`: agreement with the equal-mass results of
  `ChiralVacuumClassification` at s = π.
* `pi_aligned_iff`, `pi_odd_iff`: global minima on the odd residual branch at s = π.
* `near_equal_mass_error`, `right_triangle_error`: failure of the large-coupling formula near π.
* `ordering_insufficient`, `quadrant_ordering_insufficient`: ordering masses below the coupling
  does not make the error small.

The reduced potential has masses a, b and coupling c = 2|λ|f²/B, for f, B > 0. The error at s
is the absolute difference between a sin u and the printed formula at s. A probability law
with the stated characteristic function is a hypothesis wherever it occurs.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Filter MeasureTheory Topology Set LeanHEP
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_128

section Capture

variable {L : ℝ} [hL : Fact (0 < L)] {ρ : AddCircle L → ℝ} {A : Set (AddCircle L)}

/-- The integral over y ∈ A of ρ(y − x), on the circle ℝ/Lℤ with total length L. -/
def capture (ρ : AddCircle L → ℝ) (A : Set (AddCircle L)) (x : AddCircle L) : ℝ :=
  ∫ y in A, ρ (y - x)

/-- For integrable ρ and any set A, the capture function is continuous. -/
theorem capture_continuous (hρ : Integrable ρ) (A : Set (AddCircle L)) :
    Continuous (capture ρ A) := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨g, hg, hgi⟩ := hρ.exists_boundedContinuous_integral_sub_le (half_pos hε)
  refine ⟨fun x => ∫ y in A, g (y - x), ?_, fun x => hu ?_⟩
  · refine continuous_of_dominated (bound := fun _ => ‖g‖) (fun x => ?_)
      (fun x => Eventually.of_forall fun y => g.norm_coe_le_norm _) (integrable_const _)
      (Eventually.of_forall fun y => by fun_prop)
    exact (by fun_prop : Continuous fun y => g (y - x)).aestronglyMeasurable
  · have hs := hρ.comp_sub_right x
    have hg' := hgi.comp_sub_right x
    rw [Real.dist_eq, capture, ← integral_sub hs.integrableOn hg'.integrableOn]
    calc |∫ y in A, (ρ (y - x) - g (y - x))|
        ≤ ∫ y in A, ‖ρ (y - x) - g (y - x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖ρ (y - x) - g (y - x)‖ :=
        setIntegral_le_integral (hs.sub hg').norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ = ∫ y, ‖ρ y - g y‖ := integral_sub_right_eq_self (fun y => ‖ρ y - g y‖) x
      _ < ε := hg.trans_lt (half_lt_self hε)

lemma shift_nonneg (h0 : 0 ≤ᵐ[volume] ρ) (x : AddCircle L) : 0 ≤ᵐ[volume] fun y => ρ (y - x) :=
  (measurePreserving_sub_right (volume : Measure (AddCircle L)) x).quasiMeasurePreserving.ae
    (p := fun y => 0 ≤ ρ y) h0

/-- For integrable ρ ≥ 0 almost everywhere with ∫ρ = 1, the captured fraction lies in [0,1]
at every point. -/
theorem capture_mem_Icc (hρ : Integrable ρ) (h0 : 0 ≤ᵐ[volume] ρ) (h1 : ∫ y, ρ y = 1)
    (A : Set (AddCircle L)) (x : AddCircle L) : capture ρ A x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae (ae_restrict_of_ae (shift_nonneg h0 x)), ?_⟩
  refine (setIntegral_le_integral (hρ.comp_sub_right x) (shift_nonneg h0 x)).trans_eq ?_
  rw [integral_sub_right_eq_self ρ x, h1]

/-- For integrable ρ and measurable A, the integral of the capture function is |A| ∫ρ. -/
theorem capture_integral (hρ : Integrable ρ) (hA : MeasurableSet A) :
    ∫ x, capture ρ A x = volume.real A * ∫ y, ρ y := by
  have h := integral_convolution (μ := volume) (ν := volume) (ContinuousLinearMap.mul ℝ ℝ)
    (f := A.indicator fun _ => (1 : ℝ)) (g := fun y => ρ (-y))
    ((integrable_const (1 : ℝ)).indicator hA) hρ.comp_neg
  simp only [ContinuousLinearMap.mul_apply', integral_indicator_const _ hA, smul_eq_mul, mul_one,
    integral_neg_eq_self] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [capture, convolution, ContinuousLinearMap.mul_apply', neg_sub]
  rw [← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ A <;> simp [hy]

/-- For integrable ρ with ∫ρ = 1 and measurable A, the integral of the capture
function is strictly between 0 and L
exactly when 0 < |A| < L. -/
theorem capture_proper_iff (hρ : Integrable ρ) (h1 : ∫ y, ρ y = 1) (hA : MeasurableSet A) :
    (0 < ∫ x, capture ρ A x ∧ ∫ x, capture ρ A x < L) ↔
      0 < volume.real A ∧ volume.real A < L := by
  rw [capture_integral hρ hA, h1, mul_one]

/-- A set of measure zero captures nothing, at every x. -/
theorem capture_null (h : volume A = 0) (x : AddCircle L) : capture ρ A x = 0 :=
  setIntegral_measure_zero _ h

/-- A set whose complement has measure zero captures ∫ρ, at every x. -/
theorem capture_full (h : volume Aᶜ = 0) (x : AddCircle L) : capture ρ A x = ∫ y, ρ y := by
  rw [capture, setIntegral_congr_set (show A =ᵐ[volume] univ from ae_eq_univ.mpr h),
    setIntegral_univ, integral_sub_right_eq_self ρ x]

/-- For 0 < 2r < L the closed arc of radius r about any centre has length 2r, strictly
between 0 and L. -/
theorem arc_proper (z : AddCircle L) {r : ℝ} (h0 : 0 < r) (h : 2 * r < L) :
    volume.real (Metric.closedBall z r) = 2 * r ∧ 0 < 2 * r ∧ 2 * r < L := by
  refine ⟨?_, by linarith, h⟩
  rw [measureReal_def, AddCircle.volume_closedBall, min_eq_right h.le,
    ENNReal.toReal_ofReal (by linarith)]

lemma circle_length : (volume : Measure (AddCircle L)).real univ = L := by
  rw [measureReal_def, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le]

/-- Let κ > 0, let ρ be integrable, nonnegative almost everywhere with ∫ρ = 1, and let A be
measurable with 0 < |A| < L. Then the finite-volume function phi of the captured fraction is
not 2π-periodic. -/
theorem capture_nonperiodic {κ : ℝ} (hκ : 0 < κ) (hρ : Integrable ρ) (h0 : 0 ≤ᵐ[volume] ρ)
    (h1 : ∫ y, ρ y = 1) (hA : MeasurableSet A) (hl : 0 < volume.real A)
    (hr : volume.real A < L) :
    ¬ Function.Periodic (T001_112.phi volume (capture ρ A) κ) (2 * Real.pi) := by
  obtain ⟨ha, hb⟩ := (capture_proper_iff hρ h1 hA).mpr ⟨hl, hr⟩
  exact T001_112.proper_window_nonperiodic hκ (capture_continuous hρ A)
    (capture_mem_Icc hρ h0 h1 A) ha (by rwa [circle_length])

/-- Under the hypotheses of `capture_nonperiodic` except 0 < |A| < L, periodicity holds exactly
when A or its complement has measure zero. -/
theorem capture_periodic_iff {κ : ℝ} (hκ : 0 < κ) (hρ : Integrable ρ) (h0 : 0 ≤ᵐ[volume] ρ)
    (h1 : ∫ y, ρ y = 1) (hA : MeasurableSet A) :
    Function.Periodic (T001_112.phi volume (capture ρ A) κ) (2 * Real.pi) ↔
      volume A = 0 ∨ volume Aᶜ = 0 := by
  constructor
  · intro hp
    by_contra! hc
    refine capture_nonperiodic hκ hρ h0 h1 hA ?_ ?_ hp
    · exact ENNReal.toReal_pos hc.1 (measure_ne_top _ _)
    · have := measureReal_add_measureReal_compl (μ := volume) hA
      rw [circle_length] at this
      have hpos : 0 < volume.real Aᶜ := ENNReal.toReal_pos hc.2 (measure_ne_top _ _)
      linarith
  · intro h
    refine (T001_112.phi_periodic hκ (capture_continuous hρ A).measurable
      (Eventually.of_forall (capture_mem_Icc hρ h0 h1 A))).mpr (Eventually.of_forall fun x => ?_)
    rcases h with h | h
    · exact Or.inl (capture_null h x)
    · exact Or.inr ((capture_full h x).trans h1)

/-- Under the hypotheses of `capture_nonperiodic`, no probability law on ℝ whose cosine
transform is phi is carried by the integers. -/
theorem capture_law_not_integer {κ : ℝ} (hκ : 0 < κ) (hρ : Integrable ρ)
    (h0 : 0 ≤ᵐ[volume] ρ) (h1 : ∫ y, ρ y = 1) (hA : MeasurableSet A)
    (hl : 0 < volume.real A) (hr : volume.real A < L) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ t, (∫ q, Real.cos (t * q) ∂ν) = T001_112.phi volume (capture ρ A) κ t) :
    ¬ ∀ᵐ q ∂ν, ∃ z : ℤ, q = (z : ℝ) := by
  intro h
  have hu := Eventually.of_forall (f := ae volume) (capture_mem_Icc hρ h0 h1 A)
  have hm := (capture_continuous hρ A).measurable
  exact capture_nonperiodic hκ hρ h0 h1 hA hl hr ((T001_112.phi_periodic hκ hm hu).mpr
    ((T001_112.phi_two_pi hκ hm hu).mp ((T001_112.law_integer_iff ν hν).mp h)))

end Capture

section Guard

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ} {κ : ℝ}

/-- For κ ≥ 0 the function phi is at most 1. -/
theorem phi_le_one (hκ : 0 ≤ κ) (t : ℝ) : T001_112.phi μ p κ t ≤ 1 := by
  rw [T001_112.phi, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (integral_nonpos fun x => sub_nonpos.mpr (Real.cos_le_one _))

/-- For a finite measure, κ < 0, and measurable p with values in [0,1] almost everywhere that is
not zero almost everywhere, phi exceeds 1 at t = 1. -/
theorem one_lt_phi [IsFiniteMeasure μ] (hκ : κ < 0) (hp : Measurable p)
    (hu : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1) (hn : ¬ p =ᵐ[μ] 0) : 1 < T001_112.phi μ p κ 1 := by
  have hc : Integrable (fun x => Real.cos (1 * p x)) μ :=
    (integrable_const (1 : ℝ)).mono' (hp.const_mul _).cos.aestronglyMeasurable
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hi : Integrable (fun x => 1 - Real.cos (1 * p x)) μ := (integrable_const 1).sub hc
  have hpos : 0 < ∫ x, (1 - Real.cos (1 * p x)) ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun x => sub_nonneg.mpr (Real.cos_le_one _))
      fun h => hn ?_
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun x => sub_nonneg.mpr (Real.cos_le_one _)) hi).mp h.symm
    filter_upwards [hz, hu] with x hx hb
    have h1 : Real.cos (p x) = 1 := by
      have : 1 - Real.cos (1 * p x) = 0 := hx
      rw [one_mul] at this; linarith
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hb.1, Real.pi_pos])
      (by linarith [hb.2, Real.pi_gt_three])).mp h1
  have he : (∫ x, (Real.cos (1 * p x) - 1) ∂μ) = -∫ x, (1 - Real.cos (1 * p x)) ∂μ := by
    rw [← integral_neg]; simp
  rw [T001_112.phi, Real.one_lt_exp_iff, he]
  nlinarith

/-- For a finite measure and p as in `one_lt_phi`, a probability law with characteristic function
phi exists only if κ ≥ 0. -/
theorem kappa_nonneg_of_charFun [IsFiniteMeasure μ] (hp : Measurable p)
    (hu : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1) (hn : ¬ p =ᵐ[μ] 0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    0 ≤ κ := by
  by_contra! hκ
  have h := norm_charFun_le_one (μ := ν) 1
  rw [hν, Complex.norm_real, Real.norm_eq_abs] at h
  exact absurd ((le_abs_self _).trans h) (one_lt_phi hκ hp hu hn).not_ge

/-- For a finite measure, κ ≥ 0, measurable |p| ≤ 1, and a probability law with finite second
moment and characteristic function phi: the characteristic function is bounded by 1, the mean is
zero, and the second moment is 2κ∫p², which is nonnegative. -/
theorem gas_moments_guarded [IsFiniteMeasure μ] (hκ : 0 ≤ κ) (hp : Measurable p)
    (hb : ∀ x, |p x| ≤ 1) (ν : Measure ℝ) [IsProbabilityMeasure ν] (h₂ : MemLp id 2 ν)
    (hν : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    (∀ t, T001_112.phi μ p κ t ≤ 1) ∧ (∫ q, q ∂ν) = 0 ∧
      (∫ q, q ^ 2 ∂ν) = 2 * κ * ∫ x, p x ^ 2 ∂μ ∧ 0 ≤ 2 * κ * ∫ x, p x ^ 2 ∂μ := by
  obtain ⟨h, h'⟩ := T001_112.gas_moments μ p κ hp hb ν h₂ hν
  exact ⟨phi_le_one hκ, h, h', mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)⟩

/-- Let κ ≥ 0, Ω > 0, and let p be integrable with values in [0,1] and ∫p = ℓ > 0. The
second moment per volume of the unrestricted integer-charge gas at zero phase, `T001_103`, minus
2κ∫p²/ℓ equals 2κ∫p(1−p)/ℓ, and this is nonnegative. -/
theorem integer_gas_comparison (hi : Integrable p μ) (hb : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    {l Ω : ℝ} (hκ : 0 ≤ κ) (hl : 0 < l) (hm : ∫ x, p x ∂μ = l) (hΩ : 0 < Ω) :
    T001_103.susceptibility κ Ω 0 - ((2 * κ * (∫ x, p x ^ 2 ∂μ) / l : ℝ) : ℂ) =
      ((2 * κ * (∫ x, p x * (1 - p x) ∂μ) / l : ℝ) : ℂ) ∧
    0 ≤ 2 * κ * (∫ x, p x * (1 - p x) ∂μ) / l := by
  have hn : 0 ≤ ∫ x, p x * (1 - p x) ∂μ :=
    integral_nonneg fun x => mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)
  refine ⟨?_, by positivity⟩
  rw [T001_103.phased_moment κ 0 hΩ, ← Complex.ofReal_sub]
  congr 1
  rcases hκ.eq_or_lt with rfl | hκ
  · simp
  · rw [← (T001_112.point_comparison hi hb hκ hl hm).1]
    simp

/-- With ρ and A as in `capture_nonperiodic` and κ, Ω > 0, the captured second moment per
length |A| lies strictly below the second moment per volume of the integer-charge gas of
`T001_103` at zero phase, whose value is 2κ. -/
theorem capture_below_integer_gas {L : ℝ} [hL : Fact (0 < L)] {ρ : AddCircle L → ℝ}
    {A : Set (AddCircle L)} (hκ : 0 < κ) (hρ : Integrable ρ)
    (h0 : 0 ≤ᵐ[volume] ρ) (h1 : ∫ y, ρ y = 1) (hA : MeasurableSet A)
    (hl : 0 < volume.real A) (hr : volume.real A < L) {Ω : ℝ} (hΩ : 0 < Ω) :
    2 * κ * (∫ x, capture ρ A x ^ 2) / volume.real A < (T001_103.susceptibility κ Ω 0).re ∧
      T001_103.susceptibility κ Ω 0 = ((2 * κ : ℝ) : ℂ) := by
  have hc := capture_continuous hρ A
  have hb := capture_mem_Icc hρ h0 h1 A
  have hs : T001_103.susceptibility κ Ω 0 = ((2 * κ : ℝ) : ℂ) := by
    rw [T001_103.phased_moment κ 0 hΩ]; simp
  refine ⟨?_, hs⟩
  have hi : Integrable (capture ρ A) := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hm : ∫ x, capture ρ A x = volume.real A := by rw [capture_integral hρ hA, h1, mul_one]
  have hcmp := (T001_112.point_comparison hi hb hκ hl hm).1
  have hq : Integrable (fun x => capture ρ A x * (1 - capture ρ A x)) :=
    (by fun_prop : Continuous fun x => capture ρ A x * (1 - capture ρ A x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpos : 0 < ∫ x, capture ρ A x * (1 - capture ρ A x) := by
    have hnn : ∀ x, 0 ≤ capture ρ A x * (1 - capture ρ A x) :=
      fun x => mul_nonneg (hb x).1 (sub_nonneg.mpr (hb x).2)
    refine lt_of_le_of_ne (integral_nonneg hnn) fun h => ?_
    have hz := (integral_eq_zero_iff_of_nonneg hnn hq).mp h.symm
    refine capture_nonperiodic hκ hρ h0 h1 hA hl hr ((T001_112.phi_periodic hκ hc.measurable
      (Eventually.of_forall hb)).mpr (hz.mono fun x hx => ?_))
    rcases mul_eq_zero.mp (show capture ρ A x * (1 - capture ρ A x) = 0 from hx) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have : 0 < 2 * κ * (∫ x, capture ρ A x * (1 - capture ρ A x)) / volume.real A := by positivity
  rw [hs, Complex.ofReal_re]
  linarith

end Guard

section Box

/-- For w, l > 0 the box profile on the line gives, per window length l and including the
factor 2κ, the value 2κ(l/w − l²/(3w²)) for l ≤ w and 2κ(1 − w/(3l)) for w ≤ l. -/
theorem box_moment (κ : ℝ) {w l : ℝ} (hw : 0 < w) (hl : 0 < l) :
    (l ≤ w → 2 * κ * (∫ x, T001_112.boxFraction w l x ^ 2) / l =
      2 * κ * (l / w - l ^ 2 / (3 * w ^ 2))) ∧
    (w ≤ l → 2 * κ * (∫ x, T001_112.boxFraction w l x ^ 2) / l = 2 * κ * (1 - w / (3 * l))) :=
  ⟨fun h => by rw [mul_div_assoc, T001_112.box_small hl h],
    fun h => by rw [mul_div_assoc, T001_112.box_large hw h]⟩

/-- For w > 0, at box width and window length both w, the box value on the line is 4κ/3. -/
theorem box_moment_equal (κ : ℝ) {w : ℝ} (hw : 0 < w) :
    2 * κ * (∫ x, T001_112.boxFraction w w x ^ 2) / w = 4 * κ / 3 := by
  rw [(box_moment κ hw hw).2 le_rfl]
  field_simp
  ring

/-- For κ, w, l > 0 the box value on the line is positive and strictly below 2κ. -/
theorem box_moment_lt {κ w l : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hl : 0 < l) :
    0 < 2 * κ * (∫ x, T001_112.boxFraction w l x ^ 2) / l ∧
      2 * κ * (∫ x, T001_112.boxFraction w l x ^ 2) / l < 2 * κ := by
  rcases le_total l w with h | h
  · rw [(box_moment κ hw hl).1 h]
    set r := l / w with hr
    have h0 : 0 < r := div_pos hl hw
    have h1 : r ≤ 1 := (div_le_one hw).mpr h
    have he : l ^ 2 / (3 * w ^ 2) = r ^ 2 / 3 := by rw [hr]; field_simp
    rw [he]
    constructor
    · exact mul_pos (by positivity) (by nlinarith)
    · nlinarith [mul_pos hκ (show 0 < 1 - r + r ^ 2 / 3 by nlinarith)]
  · rw [(box_moment κ hw hl).2 h]
    have h0 : 0 < w / (3 * l) := by positivity
    have h1 : w / (3 * l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ⟨mul_pos (by positivity) (by linarith), by nlinarith⟩

/-- For fixed box width w > 0 the box value on the line tends to 2κ as the window length
tends to infinity. -/
theorem box_moment_limit (κ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun l : ℝ => 2 * κ * (∫ x, T001_112.boxFraction w l x ^ 2) / l) atTop
      (𝓝 (2 * κ)) := by
  have h : Tendsto (fun l : ℝ => 2 * κ * (1 - w / (3 * l))) atTop (𝓝 (2 * κ * (1 - 0))) :=
    ((tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))).const_sub
      1).const_mul _
  rw [sub_zero, mul_one] at h
  exact h.congr' ((eventually_ge_atTop w).mono fun l hl =>
    ((box_moment κ hw (hw.trans_le hl)).2 hl).symm)

variable {L : ℝ} [hL : Fact (0 < L)]

/-- The points of the circle ℝ/Lℤ whose representative in (0,L] is at most l. -/
def arc (L : ℝ) [Fact (0 < L)] (l : ℝ) : Set (AddCircle L) :=
  {z | ((AddCircle.equivIoc L 0 z : Ioc (0 : ℝ) (0 + L)) : ℝ) ≤ l}

lemma arc_measurable (l : ℝ) : MeasurableSet (arc L l) :=
  measurableSet_le (measurable_subtypeVal.comp (AddCircle.measurableEquivIoc L 0).measurable)
    measurable_const

lemma coe_mem_arc {l s : ℝ} (h0 : 0 ≤ l) (hs : s ∈ Ioc (l - L) L) :
    (s : AddCircle L) ∈ arc L l ↔ s ∈ Ioc 0 l := by
  have key (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) (0 + L)) :
      ((AddCircle.equivIoc L 0 (r : AddCircle L) : Ioc (0 : ℝ) (0 + L)) : ℝ) = r := by
    have := (AddCircle.equivIoc L 0).apply_symm_apply ⟨r, hr⟩
    exact congrArg Subtype.val this
  rcases le_or_gt s 0 with h | h
  · have he : ((s + L : ℝ) : AddCircle L) = s := AddCircle.coe_add_period L s
    rw [← he, arc, mem_ofPred_eq, key _ ⟨by linarith [hs.1], by linarith⟩]
    constructor
    · intro h'; linarith [hs.1]
    · intro h'; linarith [h'.1]
  · rw [arc, mem_ofPred_eq, key s ⟨h, by linarith [hs.2]⟩]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩

/-- Density 1/w on `arc L w`, which has length w when 0 ≤ w ≤ L, and 0 elsewhere. -/
def boxDensity (L : ℝ) [Fact (0 < L)] (w : ℝ) : AddCircle L → ℝ :=
  (arc L w).indicator fun _ => 1 / w

lemma arc_length {l : ℝ} (h0 : 0 ≤ l) (hl : l ≤ L) : volume.real (arc L l) = l := by
  rw [← integral_indicator_one (arc_measurable l), ← AddCircle.integral_preimage L 0,
    ← integral_indicator measurableSet_Ioc]
  have he : (Ioc (0 : ℝ) (0 + L)).indicator (fun a : ℝ => (arc L l).indicator 1 (a : AddCircle L)) =
      (Ioc (0 : ℝ) l).indicator (1 : ℝ → ℝ) := by
    funext s
    by_cases hs : s ∈ Ioc (0 : ℝ) (0 + L)
    · rw [indicator_of_mem hs]
      have := coe_mem_arc (L := L) h0 (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      by_cases h : s ∈ Ioc (0 : ℝ) l
      · rw [indicator_of_mem h, indicator_of_mem (this.mpr h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (this.mp h'))]
    · rw [indicator_of_notMem hs, indicator_of_notMem fun h : s ∈ Ioc (0 : ℝ) l => hs ⟨h.1, by linarith [h.2]⟩]
  rw [he, integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le h0, sub_zero]

/-- For 0 < w ≤ L the box density is a normalized nonnegative integrable profile. -/
theorem boxDensity_profile {w : ℝ} (hw : 0 < w) (hwL : w ≤ L) :
    Integrable (boxDensity L w) ∧ (∀ x, 0 ≤ boxDensity L w x) ∧ ∫ x, boxDensity L w x = 1 := by
  refine ⟨(integrable_const _).indicator (arc_measurable w),
    fun x => indicator_nonneg (fun _ _ => by positivity) x, ?_⟩
  rw [boxDensity, integral_indicator_const _ (arc_measurable w), arc_length hw.le hwL, smul_eq_mul,
    mul_one_div_cancel hw.ne']

/-- For w, l > 0 with l + w ≤ L and x in (−w, L−w], the capture of the box density by the arc
of length l is the captured fraction on the line. -/
theorem capture_box {w l x : ℝ} (hw : 0 < w) (hl : 0 < l) (h : l + w ≤ L)
    (hx : x ∈ Ioc (-w) (L - w)) :
    capture (boxDensity L w) (arc L l) (x : AddCircle L) = T001_112.boxFraction w l x := by
  rw [capture, ← integral_indicator (arc_measurable l), ← AddCircle.integral_preimage L 0,
    ← integral_indicator measurableSet_Ioc]
  have he : (Ioc (0 : ℝ) (0 + L)).indicator (fun a : ℝ => (arc L l).indicator
      (fun y => boxDensity L w (y - (x : AddCircle L))) (a : AddCircle L)) =
      (Ioc x (x + w) ∩ Ioc 0 l).indicator fun _ => 1 / w := by
    funext s
    by_cases hs : s ∈ Ioc (0 : ℝ) l
    · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) (0 + L) from ⟨hs.1, by linarith [hs.2]⟩),
        indicator_of_mem ((coe_mem_arc hl.le ⟨by linarith [hs.1], by linarith [hs.2]⟩).mpr hs),
        boxDensity, ← AddCircle.coe_sub]
      have := coe_mem_arc (L := L) (l := w) (s := s - x) hw.le
        ⟨by linarith [hs.1, hx.2], by linarith [hs.2, hx.1]⟩
      by_cases h' : s ∈ Ioc x (x + w)
      · rw [indicator_of_mem (show s ∈ Ioc x (x + w) ∩ Ioc 0 l from ⟨h', hs⟩),
          indicator_of_mem (this.mpr ⟨by linarith [h'.1], by linarith [h'.2]⟩)]
      · rw [indicator_of_notMem fun hh : s ∈ Ioc x (x + w) ∩ Ioc 0 l => h' hh.1, indicator_of_notMem fun hh => h' ?_]
        have := this.mp hh
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · rw [indicator_of_notMem fun hh : s ∈ Ioc x (x + w) ∩ Ioc 0 l => hs hh.2]
      by_cases h' : s ∈ Ioc (0 : ℝ) (0 + L)
      · rw [indicator_of_mem h', indicator_of_notMem fun hh => hs
          ((coe_mem_arc hl.le ⟨by linarith [h'.1], by linarith [h'.2]⟩).mp hh)]
      · rw [indicator_of_notMem h']
  rw [he, integral_indicator_const _ (measurableSet_Ioc.inter measurableSet_Ioc), Ioc_inter_Ioc,
    Real.volume_real_Ioc, smul_eq_mul, mul_one_div]
  rfl

/-- For κ real and w, l > 0 with l + w ≤ L, the circle and line box values of 2κ∫p²/l
agree. -/
theorem circle_box_moment (κ : ℝ) {w l : ℝ} (hw : 0 < w) (hl : 0 < l) (h : l + w ≤ L) :
    2 * κ * (∫ x, capture (boxDensity L w) (arc L l) x ^ 2) / l =
      2 * κ * (∫ x, T001_112.boxFraction w l x ^ 2) / l := by
  congr 2
  rw [← AddCircle.integral_preimage L (-w)]
  rw [setIntegral_congr_fun (g := fun x => T001_112.boxFraction w l x ^ 2) measurableSet_Ioc
    fun x hx => by
      simp only
      rw [capture_box hw hl h ⟨hx.1, by linarith [hx.2]⟩]]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  rcases lt_or_ge x (-w) with h1 | h1
  · rw [T001_112.boxFraction_support w l x fun hh : x ∈ Icc (-w) l => by linarith [hh.1]]; norm_num
  rcases h1.eq_or_lt with h1 | h1
  · rw [← h1, T001_112.boxFraction]
    have : min (-w + w) l - max (-w) 0 ≤ 0 := by
      rw [neg_add_cancel, min_eq_left hl.le, max_eq_right (by linarith)]; simp
    rw [max_eq_right this]; simp
  · have h2 : l < x := by
      by_contra! h2
      exact hx ⟨h1, by linarith⟩
    rw [T001_112.boxFraction_support w l x fun hh : x ∈ Icc (-w) l => by linarith [hh.2]]; norm_num

/-- The box formula of the line fails under wrap-around. For κ > 0, the full-circle box w = L and
an arc of length 0 < l < L, the captured fraction is l/L everywhere, so 2κ∫p²/l = 2κ l/L. This
exceeds the line value 2κ(l/L − l²/(3L²)). -/
theorem circle_box_wraps {κ l : ℝ} (hκ : 0 < κ) (hl : 0 < l) (hlL : l < L) :
    (∀ x, capture (boxDensity L L) (arc L l) x = l / L) ∧
    2 * κ * (∫ x, capture (boxDensity L L) (arc L l) x ^ 2) / l = 2 * κ * (l / L) ∧
    2 * κ * (∫ x, T001_112.boxFraction L l x ^ 2) / l <
      2 * κ * (∫ x, capture (boxDensity L L) (arc L l) x ^ 2) / l := by
  have hL0 : 0 < L := hL.out
  have hp : ∀ x, capture (boxDensity L L) (arc L l) x = l / L := by
    intro x
    have hd : ∀ y, boxDensity L L y = 1 / L := fun y => indicator_of_mem
      (show _ ≤ L by simpa using (AddCircle.equivIoc L 0 y).2.2) _
    simp only [capture, hd]
    rw [setIntegral_const, arc_length hl.le hlL.le, smul_eq_mul, mul_one_div]
  have hv : 2 * κ * (∫ x, capture (boxDensity L L) (arc L l) x ^ 2) / l = 2 * κ * (l / L) := by
    simp only [hp]
    rw [integral_const, circle_length, smul_eq_mul]
    field_simp
  refine ⟨hp, hv, ?_⟩
  rw [hv, (box_moment κ hL0 hl).1 hlL.le]
  have : 0 < l ^ 2 / (3 * L ^ 2) := by positivity
  nlinarith

/-- For κ, Ω > 0, 0 < w ≤ L and 0 < l < L, the box captured by the arc of length l gives a
function phi that is not 2π-periodic and a second moment per length strictly below that of the
integer-charge gas of `T001_103` at zero phase. -/
theorem circle_box_nonperiodic {κ w l Ω : ℝ} (hκ : 0 < κ) (hw : 0 < w) (hwL : w ≤ L)
    (hl : 0 < l) (hlL : l < L) (hΩ : 0 < Ω) :
    ¬ Function.Periodic (T001_112.phi volume (capture (boxDensity L w) (arc L l)) κ)
      (2 * Real.pi) ∧
    2 * κ * (∫ x, capture (boxDensity L w) (arc L l) x ^ 2) / l <
      (T001_103.susceptibility κ Ω 0).re := by
  obtain ⟨hi, h0, h1⟩ := boxDensity_profile hw hwL
  have hv := arc_length hl.le hlL.le
  have ha : 0 < volume.real (arc L l) := by rwa [hv]
  have hb : volume.real (arc L l) < L := by rwa [hv]
  have h := (capture_below_integer_gas hκ hi (Eventually.of_forall h0) h1 (arc_measurable l)
    ha hb hΩ).1
  rw [hv] at h
  exact ⟨capture_nonperiodic hκ hi (Eventually.of_forall h0) h1 (arc_measurable l) ha hb, h⟩

end Box

section Potential

open Real LeanHEP.Topics.StrongCP.ChiralVacuumClassification
open T001_116 (radius radius_sq radius_nonneg stationary_of_min pi_global_min_iff)

/-- For a, b, c > 0 the potential at s = π, up to a constant, is a sum of two squares. -/
theorem pi_sum_of_squares {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (u v : ℝ) :
    reducedPotential a b c π u v + a * b / (2 * c) + c * (a ^ 2 + b ^ 2) / (2 * a * b) =
      c / (2 * a * b) * ((a * cos u + b * cos v - a * b / c) ^ 2 +
        (a * sin u - b * sin v) ^ 2) := by
  unfold reducedPotential
  rw [show π - u - v = π - (u + v) by ring, cos_pi_sub, cos_add]
  field_simp
  linear_combination (-(a ^ 2 * c ^ 2)) * sin_sq_add_cos_sq u +
    (-(b ^ 2 * c ^ 2)) * sin_sq_add_cos_sq v

/-- For a, b, c > 0 with |a−b| ≤ ab/c ≤ a+b, the global minimizers at s = π are exactly the
points where both squares in `pi_sum_of_squares` vanish. -/
theorem pi_interior_min_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : |a - b| ≤ a * b / c) (hu : a * b / c ≤ a + b) (u v : ℝ) :
    IsGlobalMinimizer (reducedPotential a b c π) u v ↔
      a * cos u + b * cos v = a * b / c ∧ a * sin u = b * sin v := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (pi_global_min_iff ha hb hc u v).mp h
    rw [min_eq_right hu, max_eq_right hl] at h2
    have hs := stationary_of_min h
    exact ⟨h1.trans h2, hs.1.trans hs.2.symm⟩
  · rintro ⟨h1, h2⟩ u' v'
    have e := pi_sum_of_squares ha hb hc u v
    have e' := pi_sum_of_squares ha hb hc u' v'
    rw [h1, h2, sub_self, sub_self] at e
    have : 0 ≤ c / (2 * a * b) * ((a * cos u' + b * cos v' - a * b / c) ^ 2 +
        (a * sin u' - b * sin v') ^ 2) := by positivity
    norm_num at e
    linarith

/-- The size of the current at a global minimizer at s = π when |a−b| ≤ ab/c ≤ a+b, for
a, b, c > 0. -/
def piCurrent (a b c : ℝ) : ℝ :=
  √(((a + b) ^ 2 * c ^ 2 - (a * b) ^ 2) * ((a * b) ^ 2 - (a - b) ^ 2 * c ^ 2)) / (2 * a * b * c)

lemma piCurrent_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : |a - b| ≤ a * b / c) (hu : a * b / c ≤ a + b) :
    piCurrent a b c ^ 2 =
      ((a + b) ^ 2 * c ^ 2 - (a * b) ^ 2) * ((a * b) ^ 2 - (a - b) ^ 2 * c ^ 2) /
        (2 * a * b * c) ^ 2 := by
  have h1 : |a - b| * c ≤ a * b := (le_div_iff₀ hc).mp hl
  have h2 : a * b ≤ (a + b) * c := (div_le_iff₀ hc).mp hu
  have h3 : (a - b) ^ 2 * c ^ 2 ≤ (a * b) ^ 2 := by
    rw [← sq_abs (a - b), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have h4 : (a * b) ^ 2 ≤ (a + b) ^ 2 * c ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 2
  rw [piCurrent, div_pow, sq_sqrt (mul_nonneg (by linarith) (by linarith))]

/-- For a, b, c > 0 with |a−b| ≤ ab/c ≤ a+b, every global minimizer at s = π has current
±`piCurrent`, and one with the sign + exists. -/
theorem pi_interior_current {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : |a - b| ≤ a * b / c) (hu : a * b / c ≤ a + b) :
    (∀ u v, IsGlobalMinimizer (reducedPotential a b c π) u v →
      |a * sin u| = piCurrent a b c) ∧
    ∃ u v, IsGlobalMinimizer (reducedPotential a b c π) u v ∧ a * sin u = piCurrent a b c := by
  have hP : 0 ≤ piCurrent a b c := by unfold piCurrent; positivity
  have key : ∀ u v, IsGlobalMinimizer (reducedPotential a b c π) u v →
      |a * sin u| = piCurrent a b c := by
    intro u v h
    obtain ⟨h1, h2⟩ := (pi_interior_min_iff ha hb hc hl hu u v).mp h
    rw [← abs_of_nonneg hP, ← sq_eq_sq_iff_abs_eq_abs, piCurrent_sq ha hb hc hl hu,
      eq_div_iff (by positivity)]
    have hq : a * b / c * c = a * b := div_mul_cancel₀ _ hc.ne'
    set q := a * b / c
    set J := a * sin u with hJ
    set x := a * cos u with hx
    have e1 : J ^ 2 + x ^ 2 = a ^ 2 := by
      rw [hJ, hx]; linear_combination a ^ 2 * sin_sq_add_cos_sq u
    have e2 : J ^ 2 + (q - x) ^ 2 = b ^ 2 := by
      rw [← h1, h2]; linear_combination b ^ 2 * sin_sq_add_cos_sq v
    have e3 : 2 * q * x = q ^ 2 + a ^ 2 - b ^ 2 := by linear_combination e1 - e2
    have e4 : 4 * q ^ 2 * J ^ 2 = 4 * q ^ 2 * a ^ 2 - (q ^ 2 + a ^ 2 - b ^ 2) ^ 2 := by
      rw [← e3]; linear_combination 4 * q ^ 2 * e1
    have e5 : (2 * a * b * c) ^ 2 = 4 * (q * c) ^ 2 * c ^ 2 := by rw [hq]; ring
    rw [e5, ← hq]
    clear_value J x q
    linear_combination c ^ 4 * e4
  refine ⟨key, ?_⟩
  obtain ⟨t, ht⟩ := T001_116.crossover_radius_attained ha hb hl hu
  obtain ⟨u, hu'⟩ := T001_116.fixedSum_radius_attained a b t
  have hm : IsGlobalMinimizer (reducedPotential a b c π) u (t - u) := by
    rw [pi_global_min_iff ha hb hc, add_sub_cancel, min_eq_right hu, max_eq_right hl]
    exact ⟨hu', ht⟩
  rcases abs_eq hP |>.mp (key _ _ hm) with h | h
  · exact ⟨u, t - u, hm, h⟩
  · refine ⟨-u, -(t - u), ?_, by rw [sin_neg]; linarith⟩
    rw [pi_interior_min_iff ha hb hc hl hu] at hm ⊢
    rw [cos_neg, cos_neg, sin_neg, sin_neg]
    exact ⟨hm.1, by linarith [hm.2]⟩

/-! ### Equal masses -/

/-- For a > 0 and a < 2c, the a = b case of the radius criterion of `T001_116` at s = π selects
exactly the canted vacua of `ChiralVacuumClassification`. -/
theorem equal_mass_canted {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a < 2 * c) (u v : ℝ) :
    (a * cos u + a * cos v = radius a a (u + v) ∧
      radius a a (u + v) = max |a - a| (min (a + a) (a * a / c))) ↔
    ∃ k l : ℤ,
      (u = arccos (a / (2 * c)) + k * (2 * π) ∧ v = arccos (a / (2 * c)) + l * (2 * π)) ∨
      (u = -arccos (a / (2 * c)) + k * (2 * π) ∧ v = -arccos (a / (2 * c)) + l * (2 * π)) :=
  (pi_global_min_iff ha ha hc u v).symm.trans
    (reducedPotential_dashen_canted_minimizers ha hc hac u v)

/-- For c > 0 and 2c ≤ a, the a = b case of the radius criterion of `T001_116` at s = π selects
exactly the aligned vacuum of `ChiralVacuumClassification`. -/
theorem equal_mass_aligned {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : 2 * c ≤ a) (u v : ℝ) :
    (a * cos u + a * cos v = radius a a (u + v) ∧
      radius a a (u + v) = max |a - a| (min (a + a) (a * a / c))) ↔
    cos u = 1 ∧ cos v = 1 := by
  rw [← pi_global_min_iff ha ha hc]
  have h := reducedPotential_dashen_aligned ha hc.le hac
  constructor
  · intro hm
    refine (h u v).2.mp (le_antisymm ?_ (h u v).1)
    exact (hm 0 0).trans_eq ((h 0 0).2.mpr (by simp))
  · intro hm u' v'
    rw [(h u v).2.mpr hm]
    exact (h u' v').1

/-- For a > 0 and a ≤ 2c with c > 0, every equal-mass global minimizer at s = π has
(a sin u)² = a²(1 − a²/(4c²)) with radius a²/c > 0. The printed large-coupling formula has a
zero denominator there and takes the value 0 by Lean's convention. -/
theorem equal_mass_current {a c u v : ℝ} (ha : 0 < a) (hc : 0 < c) (hac : a ≤ 2 * c)
    (h : IsGlobalMinimizer (reducedPotential a a c π) u v) :
    (a * sin u) ^ 2 = a ^ 2 * (1 - a ^ 2 / (4 * c ^ 2)) ∧ sin u = sin v ∧
      radius a a (u + v) = a ^ 2 / c ∧ radius a a π = 0 ∧
      largeLambdaSineFormula a a π = 0 := by
  obtain ⟨h1, h2, h3⟩ := (reducedPotential_dashen_isGlobalMinimizer_iff ha hc hac u v).mp h
  refine ⟨?_, h3, ?_, ?_, largeLambdaSineFormula_at_pi ..⟩
  · have := sin_sq_add_cos_sq u
    rw [h1] at this
    have e : sin u ^ 2 = 1 - (a / (2 * c)) ^ 2 := by linarith
    rw [mul_pow, e]; ring
  · rw [← ((pi_global_min_iff ha ha hc u v).mp h).1, h1, h2]
    field_simp; ring
  · exact (T001_116.radius_eq_zero_iff ha ha π).mpr ⟨rfl, cos_pi⟩

/-! ### Odd residual branch at s = π -/

/-- For a, b, c > 0, the point u = v = 0 is a global minimizer at s = π exactly when
c(a+b) ≤ ab. In that case every global minimizer has cos u = cos v = 1. -/
theorem pi_aligned_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IsGlobalMinimizer (reducedPotential a b c π) 0 0 ↔ c * (a + b) ≤ a * b) ∧
    (c * (a + b) ≤ a * b → ∀ u v, IsGlobalMinimizer (reducedPotential a b c π) u v →
      cos u = 1 ∧ cos v = 1) := by
  have hab : |a - b| < a + b := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hiff : a + b ≤ a * b / c ↔ c * (a + b) ≤ a * b := by
    rw [le_div_iff₀ hc, mul_comm]
  have hr : radius a b 0 = a + b := by
    rw [radius, cos_zero, show a ^ 2 + b ^ 2 + 2 * a * b * 1 = (a + b) ^ 2 by ring,
      sqrt_sq (by positivity)]
  constructor
  · rw [pi_global_min_iff ha hb hc, add_zero, hr, ← hiff]
    simp only [cos_zero, mul_one, true_and]
    constructor
    · intro h
      by_contra! hlt
      rw [min_eq_right hlt.le] at h
      exact absurd h (max_lt hab hlt).ne'
    · intro h
      rw [min_eq_left h, max_eq_right hab.le]
  · intro h u v hm
    obtain ⟨h1, h2⟩ := (pi_global_min_iff ha hb hc u v).mp hm
    rw [min_eq_left (hiff.mpr h), max_eq_right hab.le] at h2
    rw [h2] at h1
    have hu := cos_le_one u
    have hv := cos_le_one v
    constructor <;> nlinarith

/-- For a, b, c > 0, a global minimizer at s = π has a residual with negative cosine exactly
when c²(a²+b²) < a²b². -/
theorem pi_odd_iff {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : IsGlobalMinimizer (reducedPotential a b c π) u v) :
    cos (π - u - v) < 0 ↔ c ^ 2 * (a ^ 2 + b ^ 2) < (a * b) ^ 2 := by
  have h2 := ((pi_global_min_iff ha hb hc u v).mp h).2
  have hsq := radius_sq a b (u + v)
  have hp : 0 < 2 * a * b := by positivity
  rw [show π - u - v = π - (u + v) by ring, cos_pi_sub, neg_lt_zero]
  have hq : 0 < a * b / c := by positivity
  have hqs : (a * b / c) ^ 2 * c ^ 2 = (a * b) ^ 2 := by field_simp
  have hR : 0 < cos (u + v) ↔ a ^ 2 + b ^ 2 < radius a b (u + v) ^ 2 := by
    rw [hsq]
    constructor
    · intro h; nlinarith [mul_pos hp h]
    · intro h; exact pos_of_mul_pos_right (by linarith : 0 < 2 * a * b * cos (u + v)) hp.le
  have hQ : a ^ 2 + b ^ 2 < (a * b / c) ^ 2 ↔ c ^ 2 * (a ^ 2 + b ^ 2) < (a * b) ^ 2 := by
    rw [← hqs, mul_comm (c ^ 2)]
    exact (mul_lt_mul_iff_left₀ (by positivity)).symm
  rw [hR, ← hQ, h2]
  have hd : |a - b| ^ 2 < a ^ 2 + b ^ 2 := by rw [sq_abs]; nlinarith
  rcases le_total (a + b) (a * b / c) with h3 | h3
  · have hab : |a - b| ≤ a + b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [min_eq_left h3, max_eq_right hab]
    exact iff_of_true (by nlinarith) (by nlinarith)
  · rw [min_eq_right h3]
    rcases le_total |a - b| (a * b / c) with h4 | h4
    · rw [max_eq_right h4]
    · rw [max_eq_left h4]
      exact iff_of_false hd.le.not_gt
        ((pow_le_pow_left₀ hq.le h4 2).trans hd.le).not_gt

/-- For a, b, c > 0, a global minimizer at s = π with negative residual cosine requires
c < min(a,b). At a = b = c the
ordering c ≤ min(a,b) holds but every global minimizer at s = π has residual cosine 1/2. -/
theorem pi_odd_ordering {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ u v, IsGlobalMinimizer (reducedPotential a b c π) u v → cos (π - u - v) < 0 →
      c < min a b) ∧
    ∀ u v, IsGlobalMinimizer (reducedPotential a a a π) u v → cos (π - u - v) = 1 / 2 := by
  constructor
  · intro u v h hn
    have h' := (pi_odd_iff ha hb hc h).mp hn
    refine lt_min ?_ ?_
    · refine lt_of_pow_lt_pow_left₀ 2 ha.le (lt_of_mul_lt_mul_right ?_ (sq_nonneg b))
      nlinarith [mul_pos (pow_pos hc 2) (pow_pos ha 2)]
    · refine lt_of_pow_lt_pow_left₀ 2 hb.le (lt_of_mul_lt_mul_right ?_ (sq_nonneg a))
      nlinarith [mul_pos (pow_pos hc 2) (pow_pos hb 2)]
  · intro u v h
    obtain ⟨h1, h2, h3⟩ := (reducedPotential_dashen_isGlobalMinimizer_iff ha ha
      (by linarith) u v).mp h
    have e : a / (2 * a) = 1 / 2 := by field_simp
    rw [e] at h1 h2
    have := sin_sq_add_cos_sq u
    rw [show π - u - v = π - (u + v) by ring, cos_pi_sub, cos_add, h1, h2, ← h3]
    rw [h1] at this
    linarith

/-! ### Approach to s = π -/

/-- Let c > 0 and 0 < e < 2π. For global minimizers (u₀,v₀) at s = π and (u,v) at s = π − e,
the anomaly currents satisfy c sin d₀ − c e ≤ c sin d. -/
theorem current_exchange {a b c e u₀ v₀ u v : ℝ} (hc : 0 < c) (he : 0 < e) (he' : e < 2 * π)
    (h₀ : IsGlobalMinimizer (reducedPotential a b c π) u₀ v₀)
    (h : IsGlobalMinimizer (reducedPotential a b c (π - e)) u v) :
    c * sin (π - u₀ - v₀) - c * e ≤ c * sin (π - e - u - v) := by
  have h1 := h₀ u v
  have h2 := h u₀ v₀
  unfold reducedPotential at h1 h2
  set d₀ := π - u₀ - v₀ with hd₀
  set d := π - e - u - v with hd
  rw [show π - u - v = d + e by rw [hd]; ring] at h1
  rw [show π - e - u₀ - v₀ = d₀ - e by rw [hd₀]; ring] at h2
  have h3 : cos (d₀ - e) - cos d₀ ≤ cos d - cos (d + e) := by
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_left hlt hc]
  rw [cos_sub_cos, cos_sub_cos, show (d₀ - e + d₀) / 2 = d₀ - e / 2 by ring,
    show (d₀ - e - d₀) / 2 = -(e / 2) by ring, show (d + (d + e)) / 2 = d + e / 2 by ring,
    show (d - (d + e)) / 2 = -(e / 2) by ring, sin_neg] at h3
  have hs : 0 < sin (e / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h4 : sin (d₀ - e / 2) ≤ sin (d + e / 2) := by
    by_contra! hlt
    nlinarith [mul_lt_mul_of_pos_right hlt hs]
  have lip (x y : ℝ) : |sin x - sin y| ≤ |x - y| := abs_sin_sub_sin_le x y
  have h5 := (abs_le.mp ((lip (d₀ - e / 2) d₀).trans_eq
    (by rw [show d₀ - e / 2 - d₀ = -(e / 2) by ring, abs_neg, abs_of_pos (by linarith)]))).1
  have h6 := (abs_le.mp ((lip (d + e / 2) d).trans_eq
    (by rw [show d + e / 2 - d = e / 2 by ring, abs_of_pos (by linarith)]))).2
  have : sin d₀ - e ≤ sin d := by linarith
  nlinarith

/-- For a, b > 0 with a ≠ b and 0 ≤ e, the printed formula at s = π − e is at most
ab e/|a−b|. -/
theorem printed_near_pi_le {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (he : 0 ≤ e) :
    largeLambdaSineFormula a b (π - e) ≤ a * b * e / |a - b| := by
  have hd : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  have hr := (T001_116.crossover_radius_bounds ha hb (π - e)).1
  have hr' := hd.trans_le hr
  rw [T001_116.printed_formula_eq_radius ha hb _ hr', sin_pi_sub,
    div_le_div_iff₀ hr' hd]
  have h1 := sin_le he
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hr hd.le (by positivity)

/-- Let a, b, c > 0, a ≠ b and 0 < e < 2π. If (u₀,v₀) and (u,v) are global minimizers at
s = π and at s = π − e, the error of the printed formula at π − e is at least
a sin u₀ − e(c + ab/|a−b|). -/
theorem near_pi_error_lower {a b c e u₀ v₀ u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (he : 0 < e) (he' : e < 2 * π)
    (h₀ : IsGlobalMinimizer (reducedPotential a b c π) u₀ v₀)
    (h : IsGlobalMinimizer (reducedPotential a b c (π - e)) u v) :
    a * sin u₀ - e * (c + a * b / |a - b|) ≤
      |a * sin u - largeLambdaSineFormula a b (π - e)| := by
  have h1 := current_exchange hc he he' h₀ h
  rw [← (stationary_of_min h₀).1, ← (stationary_of_min h).1] at h1
  have h2 := printed_near_pi_le ha hb hab he.le
  refine le_trans ?_ (le_abs_self _)
  have : e * (c + a * b / |a - b|) = c * e + a * b * e / |a - b| := by ring
  linarith

/-- Let a, b, c > 0, 0 < e < 2π and R(π−e) > 0. With global minimizers as in
`near_pi_error_lower`, the error is at most the larger of min(a,b) minus the printed value and
min(a,b) − a sin u₀ + c e. -/
theorem near_pi_error_upper {a b c e u₀ v₀ u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (he' : e < 2 * π) (hr : 0 < radius a b (π - e))
    (h₀ : IsGlobalMinimizer (reducedPotential a b c π) u₀ v₀)
    (h : IsGlobalMinimizer (reducedPotential a b c (π - e)) u v) :
    |a * sin u - largeLambdaSineFormula a b (π - e)| ≤
      max (min a b - largeLambdaSineFormula a b (π - e)) (min a b - a * sin u₀ + c * e) := by
  have h1 := current_exchange hc he he' h₀ h
  have st := stationary_of_min h
  rw [← (stationary_of_min h₀).1, ← st.1] at h1
  have h2 := (abs_le.mp (T001_116.current_le_min ha.le hb.le (st.1.trans st.2.symm))).2
  have h3 : largeLambdaSineFormula a b (π - e) ≤ min a b := by
    obtain ⟨w, hw⟩ := T001_116.fixedSum_radius_attained a b (π - e)
    have hs := (T001_116.fixedSum_polar a b (π - e) w)
    have hzero : a * sin w = b * sin (π - e - w) := by
      rw [hs.1] at hw
      have hcos : cos (w - T001_116.massPhase a b (π - e)) = 1 := by
        apply mul_left_cancel₀ hr.ne'; simpa using hw
      have := hs.2
      rw [sin_eq_zero_of_cos_eq_one hcos, mul_zero] at this
      linarith
    have hprod : a * sin w * radius a b (π - e) = a * b * sin (π - e) := by
      rw [← hw]
      conv_rhs => rw [show π - e = w + (π - e - w) by ring, sin_add]
      linear_combination a * cos w * hzero
    rw [T001_116.printed_formula_eq_radius ha hb _ hr, ← hprod, mul_div_cancel_right₀ _ hr.ne']
    exact (abs_le.mp (T001_116.current_le_min ha.le hb.le hzero)).2
  rw [abs_le]
  constructor
  · have := le_max_right (min a b - largeLambdaSineFormula a b (π - e))
      (min a b - a * sin u₀ + c * e)
    linarith
  · have := le_max_left (min a b - largeLambdaSineFormula a b (π - e))
      (min a b - a * sin u₀ + c * e)
    linarith

/-- Let a, b, c > 0 satisfy a²(b²+c²) = b²c², so that a < b and a < c. At s = π every global
minimizer has |a sin u| = a = min(a,b) while the printed formula is 0, and for
0 < e ≤ a/(2(c + ab/|a−b|)) the error at s = π − e is at least a/2. -/
theorem right_triangle_error {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a ^ 2 * (b ^ 2 + c ^ 2) = b ^ 2 * c ^ 2) :
    a < b ∧ a < c ∧
    (∀ u v, IsGlobalMinimizer (reducedPotential a b c π) u v →
      |a * sin u - largeLambdaSineFormula a b π| = a) ∧
    ∀ e u v, 0 < e → e ≤ a / (2 * (c + a * b / |a - b|)) →
      IsGlobalMinimizer (reducedPotential a b c (π - e)) u v →
      a / 2 ≤ |a * sin u - largeLambdaSineFormula a b (π - e)| := by
  have hab : a < b := by
    refine lt_of_pow_lt_pow_left₀ 2 hb.le (lt_of_mul_lt_mul_right ?_ (sq_nonneg c))
    nlinarith [mul_pos (pow_pos ha 2) (pow_pos hb 2)]
  have hac : a < c := by
    refine lt_of_pow_lt_pow_left₀ 2 hc.le (lt_of_mul_lt_mul_right ?_ (sq_nonneg b))
    nlinarith [mul_pos (pow_pos ha 2) (pow_pos hc 2)]
  have hq : (a * b / c) ^ 2 = b ^ 2 - a ^ 2 := by
    rw [div_pow, div_eq_iff (by positivity)]; linear_combination h
  have hq0 : 0 < a * b / c := by positivity
  have hl : |a - b| ≤ a * b / c := by
    refine le_of_sq_le_sq ?_ hq0.le
    rw [sq_abs, hq]; nlinarith
  have hu : a * b / c ≤ a + b := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hq]; nlinarith
  have hP : piCurrent a b c = a := by
    have hP0 : 0 ≤ piCurrent a b c := by unfold piCurrent; positivity
    refine (sq_eq_sq₀ hP0 ha.le).mp ?_
    rw [piCurrent_sq ha hb hc hl hu, div_eq_iff (by positivity)]
    linear_combination (-(a ^ 2 * b ^ 2) + b ^ 2 * c ^ 2 - a ^ 2 * c ^ 2) * h
  obtain ⟨hall, u₀, v₀, hm, hJ⟩ := pi_interior_current ha hb hc hl hu
  refine ⟨hab, hac, fun u v hv => ?_, fun e u v he he1 hv => ?_⟩
  · rw [largeLambdaSineFormula_at_pi, sub_zero, hall u v hv, hP]
  · have hD : 0 < c + a * b / |a - b| := by positivity
    have h1 : e * (c + a * b / |a - b|) ≤ a / 2 := by
      calc _ ≤ a / (2 * (c + a * b / |a - b|)) * (c + a * b / |a - b|) :=
            mul_le_mul_of_nonneg_right he1 hD.le
        _ = a / 2 := by field_simp
    have h2 : e < 2 * π := by
      have : e * c ≤ e * (c + a * b / |a - b|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) he.le
      have : e < 1 := by
        by_contra! h'
        nlinarith
      linarith [pi_gt_three]
    have h3 := near_pi_error_lower ha hb hc hab.ne he h2 hm hv
    rw [hJ, hP] at h3
    linarith

/-- With (a,b,c) = (12,15,20) both masses lie below c, and the error at s = π is the whole
lighter mass 12 at every global minimizer. A global minimizer exists. -/
theorem ordering_insufficient :
    (∀ u v, IsGlobalMinimizer (reducedPotential 12 15 20 π) u v →
      |12 * sin u - largeLambdaSineFormula 12 15 π| = min 12 15) ∧
    ∃ u v, IsGlobalMinimizer (reducedPotential 12 15 20 π) u v := by
  have h := right_triangle_error (a := 12) (b := 15) (c := 20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨fun u v hm => (h.2.2.1 u v hm).trans (by norm_num), ?_⟩
  obtain ⟨_, u, v, hm, _⟩ := pi_interior_current (a := 12) (b := 15) (c := 20) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [abs_of_neg]) (by norm_num)
  exact ⟨u, v, hm⟩

/-- The same failure in the potential of the source. For f, B > 0, masses 12 and 15, reduced
coupling 2|λ|f²/B = 20 and ξ + θ̄ = π, every global minimizer has error 12. -/
theorem physical_ordering_insufficient {f B lam θ ξ x y : ℝ} (hf : 0 < f) (hB : 0 < B)
    (hc : T001_104.strength f B lam = 20) (hs : ξ + θ = π)
    (h : IsGlobalMinimizer (chiralCondensatePotential f B 12 15 |lam| θ ξ) x y) :
    |12 * sin (θ / 2 + x) - largeLambdaSineFormula 12 15 (ξ + θ)| = 12 := by
  have hm := (T001_116.physical_min_iff hf hB ..).mp h
  rw [hc, hs] at hm
  rw [hs, ordering_insufficient.1 _ _ hm]
  norm_num

/-- For every ratio Λ ≥ 2 and a > 0 there is b with a < b < Λa such that, with c = Λa, the error at
s = π is a = min(a,b) at every global minimizer. -/
theorem large_ratio_insufficient {a Λ : ℝ} (ha : 0 < a) (hΛ : 2 ≤ Λ) :
    ∃ b, a < b ∧ b < Λ * a ∧ ∀ u v, IsGlobalMinimizer (reducedPotential a b (Λ * a) π) u v →
      |a * sin u - largeLambdaSineFormula a b π| = min a b := by
  have hp : 0 < Λ ^ 2 - 1 := by nlinarith
  have hs : 0 < √(Λ ^ 2 - 1) := sqrt_pos.mpr hp
  have hsq := sq_sqrt hp.le
  have hb : 0 < a * Λ / √(Λ ^ 2 - 1) := by positivity
  have h := right_triangle_error ha hb (show 0 < Λ * a by positivity) (by
    rw [div_pow, hsq]; field_simp; ring)
  refine ⟨_, h.1, ?_, fun u v hm => (h.2.2.1 u v hm).trans (min_eq_left h.1.le).symm⟩
  rw [div_lt_iff₀ hs]
  have : 1 < √(Λ ^ 2 - 1) := by rw [lt_sqrt (by norm_num)]; nlinarith
  nlinarith [mul_pos (show 0 < Λ * a by positivity) (sub_pos.mpr this)]

/-- For a > 0 and real k, along s = π − k(b−a) the printed formula tends to a·ka/√(1+(ka)²) as
b decreases to a. -/
theorem printed_scaling_limit {a k : ℝ} (ha : 0 < a) :
    Tendsto (fun b => largeLambdaSineFormula a b (π - k * (b - a))) (𝓝[>] a)
      (𝓝 (a * (k * a) / √(1 + (k * a) ^ 2))) := by
  have slope (r : ℝ) : Tendsto (fun b => sin (r * (b - a)) / (b - a)) (𝓝[>] a) (𝓝 r) := by
    have hd : HasDerivAt (fun b => sin (r * (b - a))) r a := by
      have := (((hasDerivAt_id a).sub_const a).const_mul r).sin
      simpa using this
    have := hd.tendsto_slope.mono_left 
      (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun x hx => ne_of_gt hx))
    refine this.congr fun b => ?_
    simp [slope_def_field]
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun b => √(1 + 4 * a * b * (sin (k / 2 * (b - a)) / (b - a)) ^ 2))
      (𝓝[>] a) (𝓝 (√(1 + 4 * a * a * (k / 2) ^ 2))) :=
    (((hb.const_mul (4 * a)).mul ((slope (k / 2)).pow 2)).const_add 1).sqrt
  have hlim := ((hb.const_mul a).mul (slope k)).div hden (by positivity)
  rw [show a * a * k / √(1 + 4 * a * a * (k / 2) ^ 2) = a * (k * a) / √(1 + (k * a) ^ 2) by
    congr 1 <;> [ring; (congr 1; ring)]] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hab
  have hab : a < b := hab
  have hd : 0 < b - a := sub_pos.mpr hab
  have hb0 : 0 < b := ha.trans hab
  have hr : radius a b (π - k * (b - a)) =
      (b - a) * √(1 + 4 * a * b * (sin (k / 2 * (b - a)) / (b - a)) ^ 2) := by
    rw [← sqrt_sq (radius_nonneg a b _), T001_116.radius_near_pi]
    conv_rhs => rw [← sqrt_sq hd.le]
    rw [← sqrt_mul (sq_nonneg _), show k * (b - a) / 2 = k / 2 * (b - a) by ring]
    congr 1
    rw [sqrt_sq hd.le]
    field_simp
    ring
  have hpos : 0 < √(1 + 4 * a * b * (sin (k / 2 * (b - a)) / (b - a)) ^ 2) := by positivity
  rw [T001_116.printed_formula_eq_radius ha hb0 _ (by rw [hr]; positivity), hr, sin_pi_sub]
  simp only [Pi.div_apply]
  field_simp

/-- Fix a, c, k > 0 with a < 2c, and let η be below a√(1 − a²/(4c²)) − a·ka/√(1+(ka)²). For all
b > a close enough to a, every global minimizer at s = π − k(b−a) has error above η.
Here ka is the distance π − s in units of (b−a)/a. See `failure_window` for the sign of the
bound. -/
theorem near_equal_mass_error {a c k η : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k)
    (hac : a < 2 * c)
    (hη : η < a * √(1 - a ^ 2 / (4 * c ^ 2)) - a * (k * a) / √(1 + (k * a) ^ 2)) :
    ∀ᶠ b in 𝓝[>] a, ∀ u v,
      IsGlobalMinimizer (reducedPotential a b c (π - k * (b - a))) u v →
      η < |a * sin u - largeLambdaSineFormula a b (π - k * (b - a))| := by
  have hb : Tendsto (fun b : ℝ => b) (𝓝[>] a) (𝓝 a) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun b => piCurrent a b c) (𝓝[>] a) (𝓝 (a * √(1 - a ^ 2 / (4 * c ^ 2)))) := by
    have hv : piCurrent a a c = a * √(1 - a ^ 2 / (4 * c ^ 2)) := by
      rw [piCurrent, show ((a + a) ^ 2 * c ^ 2 - (a * a) ^ 2) * ((a * a) ^ 2 - (a - a) ^ 2 * c ^ 2) =
        (2 * a ^ 3 * c) ^ 2 * (1 - a ^ 2 / (4 * c ^ 2)) by field_simp; ring,
        sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
      field_simp
    rw [← hv]
    have hcont : ContinuousAt (fun b => piCurrent a b c) a := by
      unfold piCurrent
      fun_prop (disch := positivity)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlin : Tendsto (fun b => c * (k * (b - a))) (𝓝[>] a) (𝓝 0) := by
    have := ((hb.sub_const a).const_mul k).const_mul c
    simpa using this
  have hlim := (hP.sub hlin).sub (printed_scaling_limit (k := k) ha)
  rw [sub_zero] at hlim
  have hq : Tendsto (fun b => a * b / c) (𝓝[>] a) (𝓝 (a * a / c)) :=
    (hb.const_mul a).div_const c
  have hdiff : Tendsto (fun b => |a - b|) (𝓝[>] a) (𝓝 0) := by
    have := (hb.const_sub a).abs; simpa using this
  have hsum : Tendsto (fun b => a + b) (𝓝[>] a) (𝓝 (a + a)) := hb.const_add a
  have hlt : a * a / c < a + a := by rw [div_lt_iff₀ hc]; nlinarith
  have he : Tendsto (fun b => k * (b - a)) (𝓝[>] a) (𝓝 0) := by
    have := (hb.sub_const a).const_mul k; simpa using this
  filter_upwards [hlim.eventually_const_lt hη, self_mem_nhdsWithin,
    hdiff.eventually_lt hq (by positivity), hq.eventually_lt hsum hlt,
    he.eventually_lt_const (show (0 : ℝ) < 2 * π by positivity)] with b h1 hab h2 h3 h4 u v hm
  have hab : a < b := hab
  obtain ⟨_, u₀, v₀, hm₀, hJ⟩ := pi_interior_current ha (ha.trans hab) hc h2.le h3.le
  have h5 := current_exchange hc (mul_pos hk (sub_pos.mpr hab)) h4 hm₀ hm
  rw [← (stationary_of_min hm₀).1, ← (stationary_of_min hm).1, hJ] at h5
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- For a, c, k > 0 with a < 2c, the bound in `near_equal_mass_error` is positive exactly when
(ka)² < 4c²/a² − 1. -/
theorem failure_window {a c k : ℝ} (ha : 0 < a) (hc : 0 < c) (hk : 0 < k) (hac : a < 2 * c) :
    0 < a * √(1 - a ^ 2 / (4 * c ^ 2)) - a * (k * a) / √(1 + (k * a) ^ 2) ↔
      (k * a) ^ 2 < 4 * c ^ 2 / a ^ 2 - 1 := by
  have hx : 0 < k * a := mul_pos hk ha
  set x := k * a
  have hS : 0 < 1 + x ^ 2 := by positivity
  have hy : 0 ≤ 1 - a ^ 2 / (4 * c ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hr : x / √(1 + x ^ 2) = √(x ^ 2 / (1 + x ^ 2)) := by
    rw [sqrt_div (sq_nonneg x), sqrt_sq hx.le]
  rw [mul_div_assoc, ← mul_sub, mul_pos_iff_of_pos_left ha, sub_pos, hr,
    sqrt_lt_sqrt_iff (by positivity), div_lt_iff₀ hS, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  have e : (1 - a ^ 2 / (4 * c ^ 2)) * (1 + x ^ 2) - x ^ 2 =
      (4 * c ^ 2 - (x ^ 2 + 1) * a ^ 2) / (4 * c ^ 2) := by field_simp; ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-! ### Mass ordering in the first quadrant -/

/-- For a, b > 0 and a global minimizer at s = π/2, the printed value is
P = ab/√(a²+b²), and the current J = a sin u satisfies J²(c²+P²) ≤ P²c². -/
theorem quadrant_current {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : IsGlobalMinimizer (reducedPotential a b c (π / 2)) u v) :
    largeLambdaSineFormula a b (π / 2) = a * b / √(a ^ 2 + b ^ 2) ∧
    (a * sin u) ^ 2 * (c ^ 2 + (a * b / √(a ^ 2 + b ^ 2)) ^ 2) ≤
      (a * b / √(a ^ 2 + b ^ 2)) ^ 2 * c ^ 2 := by
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hr : radius a b (π / 2) = √(a ^ 2 + b ^ 2) := by simp [radius]
  have hrp : 0 < radius a b (π / 2) := by rw [hr]; positivity
  refine ⟨by rw [T001_116.printed_formula_eq_radius ha hb _ hrp, hr, sin_pi_div_two, mul_one], ?_⟩
  have st := stationary_of_min h
  have h1 : a * sin u = c * cos (u + v) := by
    rw [st.1, show π / 2 - u - v = π / 2 - (u + v) by ring, sin_pi_div_two_sub]
  have h2 := T001_116.min_current_radius h (st.1.trans st.2.symm)
  have h3 : 0 ≤ cos (u + v) := by
    have he := ((T001_116.global_min_iff_envelope ..).mp h).2 (π - (u + v))
    have e1 : cos (π / 2 - (π - (u + v))) = sin (u + v) := by
      rw [show π / 2 - (π - (u + v)) = -(π / 2 - (u + v)) by ring, cos_neg, cos_pi_div_two_sub]
    rw [cos_pi_div_two_sub, e1] at he
    have hle : radius a b (π - (u + v)) ≤ radius a b (u + v) := by linarith
    have := pow_le_pow_left₀ (radius_nonneg ..) hle 2
    rw [radius_sq, radius_sq, cos_pi_sub] at this
    have : 0 ≤ 4 * a * b * cos (u + v) := by linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hR : a ^ 2 + b ^ 2 ≤ radius a b (u + v) ^ 2 := by
    rw [radius_sq]; have : 0 ≤ 2 * a * b * cos (u + v) := by positivity
    linarith
  set J := a * sin u
  have h4 : J ^ 2 * (a ^ 2 + b ^ 2) ≤ (a * b) ^ 2 * sin (u + v) ^ 2 := by
    calc _ ≤ J ^ 2 * radius a b (u + v) ^ 2 := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
      _ = _ := by rw [← mul_pow, h2, mul_pow]
  rw [div_pow, sq_sqrt hS.le]
  have h5 : J ^ 2 = c ^ 2 * cos (u + v) ^ 2 := by rw [h1, mul_pow]
  have h6 : J ^ 2 * (c ^ 2 * (a ^ 2 + b ^ 2) + (a * b) ^ 2) ≤ (a * b) ^ 2 * c ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_left h4 (sq_nonneg c)
    have h8 : (a * b) ^ 2 * J ^ 2 = (a * b) ^ 2 * (c ^ 2 * cos (u + v) ^ 2) := by rw [h5]
    have h9 := sin_sq_add_cos_sq (u + v)
    have h10 : (a * b) ^ 2 * c ^ 2 * (sin (u + v) ^ 2 + cos (u + v) ^ 2) =
        (a * b) ^ 2 * c ^ 2 := by rw [h9, mul_one]
    linarith
  calc _ = J ^ 2 * (c ^ 2 * (a ^ 2 + b ^ 2) + (a * b) ^ 2) / (a ^ 2 + b ^ 2) := by field_simp
    _ ≤ (a * b) ^ 2 * c ^ 2 / (a ^ 2 + b ^ 2) := div_le_div_of_nonneg_right h6 hS.le
    _ = _ := by ring

/-- For a, b > 0 and 0 < c ≤ 2 min(a,b), the error at s = π/2 is at least min(a,b)/30 at every
global minimizer. This range contains couplings with min(a,b) < c. -/
theorem quadrant_ordering_insufficient {a b c u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hcm : c ≤ 2 * min a b) (h : IsGlobalMinimizer (reducedPotential a b c (π / 2)) u v) :
    min a b / 30 ≤ |a * sin u - largeLambdaSineFormula a b (π / 2)| := by
  obtain ⟨h1, h2⟩ := quadrant_current ha hb h
  rw [h1]
  set P := a * b / √(a ^ 2 + b ^ 2) with hP
  set J := a * sin u
  set m := min a b with hm
  have hm0 : 0 < m := lt_min ha hb
  have hS : 0 < a ^ 2 + b ^ 2 := by positivity
  have hP0 : 0 < P := by positivity
  have hPsq : P ^ 2 * (a ^ 2 + b ^ 2) = (a * b) ^ 2 := by
    rw [hP, div_pow, sq_sqrt hS.le]; field_simp
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  have ha2 := pow_le_pow_left₀ hm0.le hma 2
  have hb2 := pow_le_pow_left₀ hm0.le hmb 2
  have hlow : m ^ 2 ≤ 2 * P ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hS
    nlinarith [mul_le_mul_of_nonneg_left hb2 (sq_nonneg a),
      mul_le_mul_of_nonneg_left ha2 (sq_nonneg b)]
  have hup : P ≤ m := by
    have : P ^ 2 ≤ m ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hS
      rw [hPsq]
      rcases min_choice a b with hh | hh <;> rw [hm, hh] <;> nlinarith [sq_nonneg (a ^ 2), sq_nonneg (b ^ 2)]
    exact le_of_sq_le_sq this hm0.le
  by_contra! hlt
  obtain ⟨h3, h4⟩ := abs_lt.mp hlt
  have hPm : 2 / 3 * m ≤ P := by
    refine le_of_sq_le_sq ?_ hP0.le
    nlinarith
  have hJ0 : 0 < J := by linarith
  have hJP : J ^ 2 ≤ P ^ 2 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hc 2)
    nlinarith [mul_nonneg (sq_nonneg J) (sq_nonneg P)]
  have hc2 : c ^ 2 ≤ 4 * m ^ 2 := by nlinarith
  have h5 : J ^ 2 * P ^ 2 ≤ (P ^ 2 - J ^ 2) * (4 * m ^ 2) := by
    have := mul_le_mul_of_nonneg_left hc2 (sub_nonneg.mpr hJP)
    nlinarith
  have hx : P - m / 30 ≤ J := by linarith
  have h6 : (P - m / 30) ^ 2 ≤ J ^ 2 := pow_le_pow_left₀ (by linarith) hx 2
  have h7 : (P - m / 30) ^ 2 * P ^ 2 ≤ (P ^ 2 - (P - m / 30) ^ 2) * (4 * m ^ 2) := by
    calc _ ≤ J ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
      _ ≤ _ := h5
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h8 : m ^ 2 / 2 * (P - m / 30) ^ 2 ≤ (P ^ 2 - (P - m / 30) ^ 2) * (4 * m ^ 2) :=
    le_trans (by nlinarith [sq_nonneg (P - m / 30)]) h7
  have h9 : (P - m / 30) ^ 2 ≤ 8 * (P ^ 2 - (P - m / 30) ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (show 0 < m ^ 2 / 2 by positivity)
    linarith
  nlinarith [mul_pos hm0 hP0]

/-- For a, b > 0, min(a,b) < c, cos s ≥ 0 and 6 min(a,b) ≤ ε c, the error at every global
minimizer is at most ε min(a,b). -/
theorem quadrant_ratio_sufficient {a b c s u v ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : min a b < c) (hs : 0 ≤ cos s) (hε : 6 * min a b ≤ ε * c)
    (h : IsGlobalMinimizer (reducedPotential a b c s) u v) :
    |a * sin u - largeLambdaSineFormula a b s| ≤ ε * min a b := by
  have hm : 0 < min a b := lt_min ha hb
  have hc0 := hm.trans hc
  refine (T001_116.min_first_quadrant_error ha hb hc hs h).trans ?_
  rw [div_le_iff₀ hc0]
  nlinarith [mul_le_mul_of_nonneg_right hε hm.le]

end Potential

def capture_continuous_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_continuous"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_mem_Icc_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_mem_Icc"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_integral_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_integral"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_proper_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_proper_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def arc_proper_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.arc_proper"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_nonperiodic_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_nonperiodic"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_periodic_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_periodic_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_law_not_integer_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_law_not_integer"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def kappa_nonneg_of_charFun_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.kappa_nonneg_of_charFun"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def gas_moments_guarded_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.gas_moments_guarded"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def integer_gas_comparison_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.integer_gas_comparison"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def capture_below_integer_gas_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.capture_below_integer_gas"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def box_moment_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.box_moment"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def box_moment_lt_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.box_moment_lt"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def box_moment_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.box_moment_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def circle_box_moment_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.circle_box_moment"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def circle_box_wraps_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.circle_box_wraps"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def circle_box_nonperiodic_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.circle_box_nonperiodic"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pi_interior_min_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.pi_interior_min_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pi_interior_current_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.pi_interior_current"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def equal_mass_canted_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.equal_mass_canted"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def equal_mass_aligned_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.equal_mass_aligned"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def equal_mass_current_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.equal_mass_current"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pi_aligned_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.pi_aligned_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pi_odd_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.pi_odd_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def pi_odd_ordering_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.pi_odd_ordering"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def near_pi_error_lower_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.near_pi_error_lower"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def near_pi_error_upper_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.near_pi_error_upper"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def printed_scaling_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.printed_scaling_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def near_equal_mass_error_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.near_equal_mass_error"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def failure_window_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#EQ-06"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.failure_window"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 204
    lineEnd := 209
    latexLabel := some "eq:xi-varphiu-varphid"
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def right_triangle_error_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.right_triangle_error"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def ordering_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.ordering_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def physical_ordering_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.physical_ordering_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def large_ratio_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.large_ratio_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def quadrant_current_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.quadrant_current"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def quadrant_ordering_insufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.quadrant_ordering_insufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def quadrant_ratio_sufficient_provenance : ProvenanceRecord where
  registryId := "Ai:2025quf#LIMIT-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_128.quadrant_ratio_sufficient"
  kind := .extension
  source := {
    inspireKey := "Ai:2025quf"
    arxivEprint := "2511.04216v1"
    file := "clearingcomment.tex"
    lineStart := 203
    lineEnd := 203
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_128
