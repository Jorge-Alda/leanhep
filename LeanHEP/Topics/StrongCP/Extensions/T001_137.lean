import LeanHEP.Topics.StrongCP.Extensions.T001_128
import LeanHEP.Common.Provenance

/-!
# Law of the captured charge, wrapping boxes and large circles

Ai:2024cnp, cpconservation.tex L606 (LIMIT-05) and Ai:2020ptm, CPlimits.tex L1961 (LIMIT-03). This
continues T001-112 and T001-128, where a probability law with characteristic function `phi` was a
hypothesis.

* `exists_law_iff`, `law_unique`: for a finite measure and measurable `p` in `[0,1]` almost
  everywhere, that law exists exactly when `κ ≥ 0` or `p = 0` almost everywhere, and it is unique.
* `second_moment_finite`, `law_moments`: its second moment is finite if `∫ p²` is finite; mean and
  second moment for `|p| ≤ 1`.
* `law_lattice_iff`, `law_integer_iff`: when it is carried by a lattice or by the integers.
* `capture_law`: these results for the captured fraction on a circle.
* `circle_box_integral`: the box profile on the circle for `0 < w ≤ L` and `0 < l ≤ L`, including
  `l + w > L`.
* `wrapped_sq_tendsto`, `wrapped_phi_tendsto`, `line_sq_le_wrapped`: circle and line for a fixed
  law of displacements and a fixed window as `L → ∞`, with an inequality for every `L > l`.

The captured fraction is not identified with the topological charge of an instanton.

@Jorge-Alda | claude-opus-5-6 | medium
-/

open Filter MeasureTheory Topology Set LeanHEP ProbabilityTheory
open scoped NNReal ENNReal
open LeanHEP.Topics.StrongCP.Extensions.T001_128
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_137

section Law

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ} {κ : ℝ}

/-- The `n`-fold convolution power of `σ`, starting from the point mass at `0`. -/
def convPow (σ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => (convPow σ n).conv σ

instance convPow_prob (σ : Measure ℝ) [IsProbabilityMeasure σ] (n : ℕ) :
    IsProbabilityMeasure (convPow σ n) := by
  induction n with
  | zero => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac 0))
  | succ n ih => exact inferInstanceAs (IsProbabilityMeasure ((convPow σ n).conv σ))

theorem convPow_charFun (σ : Measure ℝ) [IsProbabilityMeasure σ] (n : ℕ) (t : ℝ) :
    charFun (convPow σ n) t = charFun σ t ^ n := by
  induction n with
  | zero => simp [convPow, charFun_dirac]
  | succ n ih => rw [convPow, charFun_conv, ih, pow_succ]

/-- Compound Poisson law with rate `r` and jump law `σ`. -/
def compound (r : ℝ≥0) (σ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n => ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) • convPow σ n

theorem weight_sum (r : ℝ≥0) :
    ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) = 1 := by
  have h := hasSum_one_poissonMeasure r
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable, h.tsum_eq,
    ENNReal.ofReal_one]

instance compound_prob (r : ℝ≥0) (σ : Measure ℝ) [IsProbabilityMeasure σ] :
    IsProbabilityMeasure (compound r σ) := by
  constructor
  rw [compound, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact weight_sum r

/-- Characteristic function of the compound Poisson law. -/
theorem compound_charFun (r : ℝ≥0) (σ : Measure ℝ) [IsProbabilityMeasure σ] (t : ℝ) :
    charFun (compound r σ) t = Complex.exp (r * (charFun σ t - 1)) := by
  have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (compound r σ) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h := hasSum_integral_measure hi
  rw [← charFun_apply_real] at h
  have e (n : ℕ) : (∫ x : ℝ, Complex.exp (t * x * Complex.I)
      ∂(ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) • convPow σ n)) =
      Complex.exp (-r) * ((r * charFun σ t) ^ n / n.factorial) := by
    rw [integral_smul_measure, ← charFun_apply_real, convPow_charFun,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
    push_cast
    rw [mul_pow]
    ring
  simp only [e] at h
  have h2 := (T001_102.hasSum_exp_series ((r : ℂ) * charFun σ t)).mul_left (Complex.exp (-r))
  change charFun (Measure.sum _) t = _
  rw [h.unique h2, ← Complex.exp_add]
  congr 1
  ring

/-- For a nonzero finite measure and measurable `p`, the law of `p` with a random sign. -/
def jumpLaw (μ : Measure X) (p : X → ℝ) : Measure ℝ :=
  (2 * μ univ)⁻¹ • (μ.map p + μ.map fun x => -p x)

theorem jumpLaw_prob [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hp : Measurable p) :
    IsProbabilityMeasure (jumpLaw μ p) := by
  constructor
  have h0 : μ univ ≠ 0 := by simpa using hμ
  have hn : Measurable fun x => -p x := hp.neg
  rw [jumpLaw, smul_apply, add_apply, Measure.map_apply hp MeasurableSet.univ,
    Measure.map_apply hn MeasurableSet.univ, preimage_univ, preimage_univ, ← two_mul,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (mul_ne_zero two_ne_zero h0) (by finiteness)

theorem cos_integrable [IsFiniteMeasure μ] (hp : Measurable p) (t : ℝ) :
    Integrable (fun x => Real.cos (t * p x)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ => Real.abs_cos_le_one _)

theorem jumpLaw_charFun [IsFiniteMeasure μ] (hp : Measurable p) (t : ℝ) :
    charFun (jumpLaw μ p) t = (((μ.real univ)⁻¹ * ∫ x, Real.cos (t * p x) ∂μ : ℝ) : ℂ) := by
  have hi (q : X → ℝ) (hq : Measurable q) :
      Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (μ.map q) := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hw (q : X → ℝ) (hq : Measurable q) :
      Integrable (fun x => Complex.exp (t * q x * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hn : Measurable fun x => -p x := hp.neg
  rw [charFun_apply_real, jumpLaw, integral_smul_measure,
    integral_add_measure (hi p hp) (hi _ hn), integral_map hp.aemeasurable (by fun_prop),
    integral_map hn.aemeasurable (by fun_prop), ← integral_add (hw p hp) (hw _ hn)]
  have e (x : X) : Complex.exp (t * p x * Complex.I) + Complex.exp (t * (-p x : ℝ) * Complex.I) =
      ((2 * Real.cos (t * p x) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.two_cos]
    congr 2
    ring
  simp only [e]
  rw [integral_complex_ofReal, integral_const_mul, Complex.real_smul, ENNReal.toReal_inv,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def]
  rw [← Complex.ofReal_mul]
  congr 1
  rw [mul_inv]
  ring

/-- For a finite measure, any measurable `p` and `κ ≥ 0`, a probability law with characteristic
function `phi` exists. -/
theorem exists_law [IsFiniteMeasure μ] (hp : Measurable p) (hκ : 0 ≤ κ) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      charFun ν = fun t => (T001_112.phi μ p κ t : ℂ) := by
  by_cases hμ : μ = 0
  · refine ⟨Measure.dirac 0, inferInstance, ?_⟩
    funext t
    simp [hμ, T001_112.phi, charFun_dirac]
  have hs := jumpLaw_prob hμ hp
  have hM : 0 < μ.real univ :=
    ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  refine ⟨compound (Real.toNNReal (2 * κ * μ.real univ)) (jumpLaw μ p), inferInstance, ?_⟩
  funext t
  rw [compound_charFun, jumpLaw_charFun hp, T001_112.phi, integral_sub (cos_integrable hp t)
    (integrable_const 1), integral_const, smul_eq_mul, mul_one, Complex.ofReal_exp]
  congr 1
  rw [Real.coe_toNNReal _ (by positivity), ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- Two probability laws with characteristic function `phi` are equal. -/
theorem law_unique {ν ν' : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ν']
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ))
    (h' : charFun ν' = fun t => (T001_112.phi μ p κ t : ℂ)) : ν = ν' :=
  Measure.ext_of_charFun (h.trans h'.symm)

/-- For a finite measure and measurable `p` with values in `[0,1]` almost everywhere, a probability
law with characteristic function `phi` exists exactly when `κ ≥ 0` or `p = 0` almost everywhere. -/
theorem exists_law_iff [IsFiniteMeasure μ] (hp : Measurable p)
    (hu : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1) :
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) ↔ 0 ≤ κ ∨ p =ᵐ[μ] 0 := by
  constructor
  · rintro ⟨ν, hν, h⟩
    by_contra! hn
    exact absurd (kappa_nonneg_of_charFun hp hu hn.2 ν h) hn.1.not_ge
  · rintro (h | h)
    · exact exists_law hp h
    · refine ⟨Measure.dirac 0, inferInstance, ?_⟩
      funext t
      have : ∫ x, (Real.cos (t * p x) - 1) ∂μ = 0 :=
        integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx])
      rw [T001_112.phi, this]
      simp [charFun_dirac]

theorem cos_transform {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) (t : ℝ) :
    ∫ q, Real.cos (t * q) ∂ν = T001_112.phi μ p κ t := by
  have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg Complex.re (congrFun h t)
  rw [charFun_apply_real, Complex.ofReal_re] at h2
  rw [← h2, ← RCLike.re_eq_complex_re, ← integral_re hi]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  change _ = (Complex.exp (t * q * Complex.I)).re
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem one_sub_cos_le (y : ℝ) : 1 - Real.cos y ≤ y ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := y)]

theorem quotient_eq (t q : ℝ) (ht : t ≠ 0) :
    2 * (1 - Real.cos (t * q)) / t ^ 2 = (q * Real.sinc (t * q / 2)) ^ 2 := by
  by_cases hq : q = 0
  · simp [hq]
  have h : Real.cos (t * q) = 1 - 2 * Real.sin (t * q / 2) ^ 2 := by
    rw [show t * q = 2 * (t * q / 2) by ring, Real.cos_two_mul, mul_div_cancel_left₀ _ two_ne_zero]
    linarith [Real.sin_sq_add_cos_sq (t * q / 2)]
  rw [h, Real.sinc_of_ne_zero (by positivity)]
  field_simp
  ring

/-- For a finite measure and measurable `p` with `∫ p² < ∞`, every probability law with characteristic
function `phi` has a finite second moment, for every real `κ`. -/
theorem second_moment_finite [IsFiniteMeasure μ] (hp : Measurable p)
    (h2 : Integrable (fun x => p x ^ 2) μ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) : MemLp id 2 ν := by
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * |κ| * ∫ x, p x ^ 2 ∂μ := ⟨_, rfl⟩
  have bound (t : ℝ) (ht : t ≠ 0) : ∫ q, 2 * (1 - Real.cos (t * q)) / t ^ 2 ∂ν ≤ C := by
    have hc : Integrable (fun q : ℝ => Real.cos (t * q)) ν := cos_integrable measurable_id t
    rw [integral_div, integral_const_mul, integral_sub (integrable_const 1) hc, integral_const,
      probReal_univ, one_smul, cos_transform h, div_le_iff₀ (by positivity), hC]
    have h3 : 0 ≤ ∫ x, (1 - Real.cos (t * p x)) ∂μ :=
      integral_nonneg fun x => sub_nonneg.mpr (Real.cos_le_one _)
    have h4 : ∫ x, (1 - Real.cos (t * p x)) ∂μ ≤ t ^ 2 / 2 * ∫ x, p x ^ 2 ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono ((integrable_const 1).sub (cos_integrable hp t)) (h2.const_mul _)
        fun x => ?_
      exact (one_sub_cos_le _).trans_eq (by ring)
    have h5 : ∫ x, (Real.cos (t * p x) - 1) ∂μ = -∫ x, (1 - Real.cos (t * p x)) ∂μ := by
      rw [← integral_neg]
      simp
    have h6 : 1 - T001_112.phi μ p κ t ≤ 2 * κ * ∫ x, (1 - Real.cos (t * p x)) ∂μ := by
      rw [T001_112.phi, h5]
      linarith [Real.add_one_le_exp (2 * κ * -∫ x, (1 - Real.cos (t * p x)) ∂μ)]
    have h7 : 2 * κ * ∫ x, (1 - Real.cos (t * p x)) ∂μ ≤
        2 * |κ| * (t ^ 2 / 2 * ∫ x, p x ^ 2 ∂μ) :=
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self κ]) h3).trans
        (mul_le_mul_of_nonneg_left h4 (by positivity))
    linarith
  have ht (n : ℕ) : (1 / ((n : ℝ) + 1)) ≠ 0 := by positivity
  have lim (q : ℝ) : Tendsto (fun n : ℕ => ENNReal.ofReal
      (2 * (1 - Real.cos (1 / ((n : ℝ) + 1) * q)) / (1 / ((n : ℝ) + 1)) ^ 2)) atTop
      (𝓝 (ENNReal.ofReal (q ^ 2))) := by
    refine ENNReal.tendsto_ofReal ?_
    simp only [fun n : ℕ => quotient_eq (1 / ((n : ℝ) + 1)) q (ht n)]
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * q / 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const q |>.div_const 2
    have h2 := (Real.continuous_sinc.tendsto 0).comp h1
    rw [Real.sinc_zero] at h2
    simpa using (h2.const_mul q).pow 2
  have fatou : ∫⁻ q, ENNReal.ofReal (q ^ 2) ∂ν ≤ ENNReal.ofReal C := by
    calc ∫⁻ q, ENNReal.ofReal (q ^ 2) ∂ν = ∫⁻ q, liminf (fun n : ℕ => ENNReal.ofReal
          (2 * (1 - Real.cos (1 / ((n : ℝ) + 1) * q)) / (1 / ((n : ℝ) + 1)) ^ 2)) atTop ∂ν :=
          lintegral_congr fun q => (lim q).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ q, ENNReal.ofReal
          (2 * (1 - Real.cos (1 / ((n : ℝ) + 1) * q)) / (1 / ((n : ℝ) + 1)) ^ 2) ∂ν) atTop :=
          lintegral_liminf_le fun n => by fun_prop
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal]
          · exact ENNReal.ofReal_le_ofReal (bound _ (ht n))
          · exact (((integrable_const 1).sub (cos_integrable measurable_id _)).const_mul 2).div_const _
          · exact Eventually.of_forall fun q => div_nonneg
              (mul_nonneg two_pos.le (sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q => sq_nonneg _)]
  exact fatou.trans_lt ENNReal.ofReal_lt_top

/-- For a finite measure and measurable `|p| ≤ 1`, every probability law with characteristic function
`phi` has a finite second moment, mean zero and second moment `2κ ∫ p²`. The moment hypothesis of
`T001_128.gas_moments_guarded` is not needed. -/
theorem law_moments [IsFiniteMeasure μ] (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    MemLp id 2 ν ∧ (∫ q, q ∂ν) = 0 ∧ (∫ q, q ^ 2 ∂ν) = 2 * κ * ∫ x, p x ^ 2 ∂μ := by
  have h2 : Integrable (fun x => p x ^ 2) μ :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hb x))
  have hm := second_moment_finite hp h2 h
  exact ⟨hm, T001_112.gas_moments μ p κ hp hb ν hm h⟩

/-- For a finite measure, measurable `p`, any real `κ` and `a ≠ 0`, a probability law with
characteristic function `phi` is carried by the multiples of `a` exactly when `κ = 0` or `p` takes
values in the multiples of `a` almost everywhere. -/
theorem law_lattice_iff [IsFiniteMeasure μ] (hp : Measurable p) {a : ℝ} (ha : a ≠ 0)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    (∀ᵐ q ∂ν, ∃ z : ℤ, q = z * a) ↔ κ = 0 ∨ ∀ᵐ x ∂μ, ∃ z : ℤ, p x = z * a := by
  have e (q : ℝ) (z : ℤ) : q / a = z ↔ q = z * a := div_eq_iff ha
  have h1 := T001_112.integral_cos_full_turn (μ := ν) (p := fun q => q / a) (by fun_prop)
  have h2 := T001_112.integral_cos_full_turn (μ := μ) (p := fun x => p x / a) (by fun_prop)
  simp only [e] at h1 h2
  have c (q : ℝ) : 2 * Real.pi * (q / a) = 2 * Real.pi / a * q := by ring
  simp only [c] at h1 h2
  rw [cos_transform h, probReal_univ] at h1
  rw [← h1, ← h2, T001_112.phi, Real.exp_eq_one_iff, integral_sub (cos_integrable hp _)
    (integrable_const 1), integral_const, smul_eq_mul, mul_one, mul_eq_zero, sub_eq_zero]
  simp

/-- For a finite measure and measurable `p` with values in `[0,1]` almost everywhere, a probability law
with characteristic function `phi` is carried by the integers exactly when `κ = 0` or `p` is `0` or
`1` almost everywhere. -/
theorem law_integer_iff [IsFiniteMeasure μ] (hp : Measurable p)
    (hu : ∀ᵐ x ∂μ, p x ∈ Icc (0 : ℝ) 1) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    (∀ᵐ q ∂ν, ∃ z : ℤ, q = (z : ℝ)) ↔ κ = 0 ∨ ∀ᵐ x ∂μ, p x = 0 ∨ p x = 1 := by
  have h1 := law_lattice_iff hp one_ne_zero h
  simp only [mul_one] at h1
  rw [h1]
  refine or_congr_right (eventually_congr (hu.mono fun x hx => ?_))
  constructor
  · rintro ⟨z, hz⟩
    rw [hz] at hx ⊢
    have h₀ : 0 ≤ z := by exact_mod_cast hx.1
    have h₁ : z ≤ 1 := by exact_mod_cast hx.2
    exact_mod_cast (show z = 0 ∨ z = 1 by omega)
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩

/-- Let `κ > 0`, let `ρ` be integrable on the circle of circumference `L`, nonnegative almost
everywhere with `∫ ρ = 1`, and let `A` be measurable. There is exactly one probability law with
characteristic function `phi` of the captured fraction. It has a finite second moment, mean zero and
second moment `2κ ∫ p²`. It is carried by the integers exactly when `A` or its complement has measure
zero. -/
theorem capture_law {L : ℝ} [Fact (0 < L)] {ρ : AddCircle L → ℝ} {A : Set (AddCircle L)}
    (hκ : 0 < κ) (hρ : Integrable ρ) (h0 : 0 ≤ᵐ[volume] ρ) (h1 : ∫ y, ρ y = 1)
    (hA : MeasurableSet A) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (charFun ν = fun t => (T001_112.phi volume (capture ρ A) κ t : ℂ)) ∧
      (∀ ν' : Measure ℝ, IsProbabilityMeasure ν' →
        (charFun ν' = fun t => (T001_112.phi volume (capture ρ A) κ t : ℂ)) → ν' = ν) ∧
      MemLp id 2 ν ∧ (∫ q, q ∂ν) = 0 ∧
      (∫ q, q ^ 2 ∂ν) = 2 * κ * ∫ x, capture ρ A x ^ 2 ∧
      ((∀ᵐ q ∂ν, ∃ z : ℤ, q = (z : ℝ)) ↔ volume A = 0 ∨ volume Aᶜ = 0) := by
  have hm := (capture_continuous hρ A).measurable
  have hu := capture_mem_Icc hρ h0 h1 A
  obtain ⟨ν, hν, h⟩ := exists_law (μ := volume) hm hκ.le
  obtain ⟨m0, m1, m2⟩ := law_moments hm (fun x => by
    rw [abs_of_nonneg (hu x).1]; exact (hu x).2) h
  refine ⟨ν, hν, h, fun ν' hν' h' => law_unique h' h, m0, m1, m2, ?_⟩
  rw [law_integer_iff hm (Eventually.of_forall hu) h, or_iff_right hκ.ne',
    ← T001_112.phi_periodic hκ hm (Eventually.of_forall hu), capture_periodic_iff hκ hρ h0 h1 hA]

end Law

section WrappedBox

variable {L : ℝ} [hL : Fact (0 < L)]

theorem coe_mem_arc_low {l s : ℝ} (h0 : 0 ≤ l) (hl : l ≤ L) (hs : s ∈ Ioc (-L) 0) :
    (s : AddCircle L) ∈ arc L l ↔ s ≤ l - L := by
  have h := coe_mem_arc (L := L) h0 (s := s + L) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [AddCircle.coe_add_period] at h
  rw [h]
  exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [hs.1], by linarith⟩⟩

/-- For `0 < w ≤ L`, `0 < l ≤ L` and `x` in `(-w, L-w]`, the capture of the box density by the arc of
length `l` is the captured fraction on the line plus `max(l - L - x, 0) / w`, the length of the
overlap with the shifted window divided by `w`. -/
theorem capture_box_wrapped {w l x : ℝ} (hw : 0 < w) (hwL : w ≤ L) (hl : 0 < l) (hlL : l ≤ L)
    (hx : x ∈ Ioc (-w) (L - w)) :
    capture (boxDensity L w) (arc L l) (x : AddCircle L) =
      T001_112.boxFraction w l x + max (l - L - x) 0 / w := by
  have hL0 : 0 < L := hL.out
  have e1 : capture (boxDensity L w) (arc L l) (x : AddCircle L) =
      ∫ y : AddCircle L, (arc L l).indicator (fun _ => boxDensity L w (y - (x : AddCircle L))) y := by
    rw [capture, ← integral_indicator (arc_measurable l)]
    rfl
  rw [e1, ← AddCircle.integral_preimage L x, ← integral_indicator measurableSet_Ioc]
  have he : (Ioc x (x + L)).indicator (fun a : ℝ => (arc L l).indicator
      (fun _ => boxDensity L w ((a : AddCircle L) - (x : AddCircle L))) (a : AddCircle L)) =
      fun s => (Ioc x (x + w) ∩ Ioc 0 l).indicator (fun _ => 1 / w) s +
        (Ioc x (l - L)).indicator (fun _ => 1 / w) s := by
    funext s
    by_cases hs : s ∈ Ioc x (x + L)
    · rw [indicator_of_mem hs]
      have hb : boxDensity L w ((s : AddCircle L) - (x : AddCircle L)) =
          if s ≤ x + w then 1 / w else 0 := by
        have := coe_mem_arc (L := L) (l := w) (s := s - x) hw.le
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [boxDensity, ← AddCircle.coe_sub]
        split_ifs with h
        · exact indicator_of_mem (this.mpr ⟨by linarith [hs.1], by linarith⟩) _
        · exact indicator_of_notMem (fun hh => h (by linarith [(this.mp hh).2])) _
      by_cases h1 : s ≤ x + w
      · rw [ite_eq_left h1] at hb
        have hsL : s ≤ L := by linarith [hx.2]
        rcases le_or_gt s 0 with h2 | h2
        · have h3 := coe_mem_arc_low (L := L) hl.le hlL (s := s) ⟨by linarith [hs.1, hx.1], h2⟩
          rw [indicator_of_notMem (s := Ioc x (x + w) ∩ Ioc 0 l) fun h => h2.not_gt h.2.1, zero_add]
          by_cases h4 : s ≤ l - L
          · rw [indicator_of_mem (h3.mpr h4), indicator_of_mem (show s ∈ Ioc x (l - L) from
              ⟨hs.1, h4⟩), hb]
          · rw [indicator_of_notMem (fun h => h4 (h3.mp h)),
              indicator_of_notMem fun h : s ∈ Ioc x (l - L) => h4 h.2]
        · have h3 := coe_mem_arc (L := L) hl.le (s := s) ⟨by linarith, hsL⟩
          rw [indicator_of_notMem (s := Ioc x (l - L)) fun h => by linarith [h.2], add_zero]
          by_cases h4 : s ≤ l
          · rw [indicator_of_mem (h3.mpr ⟨h2, h4⟩), indicator_of_mem
              (show s ∈ Ioc x (x + w) ∩ Ioc 0 l from ⟨⟨hs.1, h1⟩, h2, h4⟩), hb]
          · rw [indicator_of_notMem (fun h => h4 (h3.mp h).2),
              indicator_of_notMem fun h : s ∈ Ioc x (x + w) ∩ Ioc 0 l => h4 h.2.2]
      · rw [ite_eq_right h1] at hb
        rw [indicator_of_notMem (s := Ioc x (x + w) ∩ Ioc 0 l) fun h => h1 h.1.2,
          indicator_of_notMem (s := Ioc x (l - L)) fun h => h1 (by linarith [h.2, hx.1]), add_zero]
        by_cases hh : (s : AddCircle L) ∈ arc L l
        · rw [indicator_of_mem hh, hb]
        · rw [indicator_of_notMem hh]
    · rw [indicator_of_notMem hs, indicator_of_notMem (s := Ioc x (x + w) ∩ Ioc 0 l) fun h =>
        hs ⟨h.1.1, by linarith [h.1.2]⟩, indicator_of_notMem (s := Ioc x (l - L)) fun h =>
        hs ⟨h.1, by linarith [h.2, hx.1]⟩, add_zero]
  have i1 : Integrable ((Ioc x (x + w) ∩ Ioc 0 l).indicator fun _ : ℝ => 1 / w) := by
    refine (integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)).mpr
      (integrableOn_const ?_)
    rw [Ioc_inter_Ioc, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have i2 : Integrable ((Ioc x (l - L)).indicator fun _ : ℝ => 1 / w) := by
    refine (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const ?_)
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  rw [he, integral_add i1 i2,
    integral_indicator_const _ (measurableSet_Ioc.inter measurableSet_Ioc),
    integral_indicator_const _ measurableSet_Ioc, Ioc_inter_Ioc, Real.volume_real_Ioc,
    Real.volume_real_Ioc, smul_eq_mul, smul_eq_mul, mul_one_div, mul_one_div]
  rfl

/-- For `0 < w ≤ L` and `0 < l ≤ L`, the integral of the squared captured fraction on the circle is
the integral on the line plus `max(l + w - L, 0)³ / (3w²)`. -/
theorem circle_box_integral {w l : ℝ} (hw : 0 < w) (hwL : w ≤ L) (hl : 0 < l) (hlL : l ≤ L) :
    ∫ x, capture (boxDensity L w) (arc L l) x ^ 2 =
      (∫ x, T001_112.boxFraction w l x ^ 2) + max (l + w - L) 0 ^ 3 / (3 * w ^ 2) := by
  rcases le_total (l + w) L with h | h
  · have h1 := circle_box_moment (L := L) (1 / 2) hw hl h
    rw [mul_one_div_cancel two_ne_zero, one_mul, one_mul, div_left_inj₀ hl.ne'] at h1
    rw [h1, max_eq_right (by linarith)]
    simp
  have hc : Continuous fun x => T001_112.boxFraction w l x ^ 2 := by
    unfold T001_112.boxFraction
    fun_prop
  have hq : Continuous fun x => (T001_112.boxFraction w l x + max (l - L - x) 0 / w) ^ 2 := by
    unfold T001_112.boxFraction
    fun_prop
  have line : ∫ x, T001_112.boxFraction w l x ^ 2 =
      (∫ x in -w..l - L, T001_112.boxFraction w l x ^ 2) +
        (∫ x in l - L..L - w, T001_112.boxFraction w l x ^ 2) +
        ∫ x in L - w..l, T001_112.boxFraction w l x ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [T001_112.boxFraction_support w l x hx]; norm_num).symm
  have circ : ∫ x, capture (boxDensity L w) (arc L l) x ^ 2 =
      (∫ x in -w..l - L, (T001_112.boxFraction w l x + max (l - L - x) 0 / w) ^ 2) +
        ∫ x in l - L..L - w, (T001_112.boxFraction w l x + max (l - L - x) 0 / w) ^ 2 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable _ _)
      (hq.intervalIntegrable _ _), intervalIntegral.integral_of_le (by linarith),
      ← AddCircle.integral_preimage L (-w), show -w + L = L - w by ring]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx => by
      simp only [capture_box_wrapped hw hwL hl hlL hx]
  have a1 : ∫ x in -w..l - L, T001_112.boxFraction w l x ^ 2 = (l + w - L) ^ 3 / (3 * w ^ 2) := by
    rw [intervalIntegral.integral_congr (g := fun x => (x + w) ^ 2 / w ^ 2) fun x hx => ?_,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ 2) w,
      integral_pow]
    · field_simp
      ring
    · rw [uIcc_of_le (by linarith)] at hx
      simp only [T001_112.boxFraction]
      rw [min_eq_left (show x + w ≤ l by linarith [hx.2]), max_eq_right (show x ≤ 0 by linarith [hx.2]), sub_zero,
        max_eq_left (show 0 ≤ x + w by linarith [hx.1]), div_pow]
  have a2 : ∫ x in L - w..l, T001_112.boxFraction w l x ^ 2 = (l + w - L) ^ 3 / (3 * w ^ 2) := by
    rw [intervalIntegral.integral_congr (g := fun x => (l - x) ^ 2 / w ^ 2) fun x hx => ?_,
      intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ 2) l,
      integral_pow]
    · field_simp
      ring
    · rw [uIcc_of_le (by linarith)] at hx
      simp only [T001_112.boxFraction]
      rw [min_eq_right (show l ≤ x + w by linarith [hx.1]), max_eq_left (show 0 ≤ x by linarith [hx.1]),
        max_eq_left (show 0 ≤ l - x by linarith [hx.2]), div_pow]
  have a3 : ∫ x in -w..l - L, (T001_112.boxFraction w l x + max (l - L - x) 0 / w) ^ 2 =
      (l + w - L) ^ 3 / w ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => ((l + w - L) / w) ^ 2) fun x hx => ?_,
      intervalIntegral.integral_const, smul_eq_mul]
    · field_simp
      ring
    · rw [uIcc_of_le (by linarith)] at hx
      simp only [T001_112.boxFraction]
      rw [min_eq_left (show x + w ≤ l by linarith [hx.2]), max_eq_right (show x ≤ 0 by linarith [hx.2]), sub_zero,
        max_eq_left (show 0 ≤ x + w by linarith [hx.1]),
        max_eq_left (show 0 ≤ l - L - x by linarith [hx.2])]
      ring
  have a4 : ∫ x in l - L..L - w, (T001_112.boxFraction w l x + max (l - L - x) 0 / w) ^ 2 =
      ∫ x in l - L..L - w, T001_112.boxFraction w l x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by linarith)] at hx
    rw [max_eq_right (show l - L - x ≤ 0 by linarith [hx.1]), zero_div, add_zero]
  rw [circ, line, a1, a2, a3, a4, max_eq_left (by linarith)]
  field_simp
  ring

/-- For `0 < w ≤ L` and `0 < l ≤ L`, the circle value is at least the line value, with equality
exactly when `l + w ≤ L`. -/
theorem circle_box_ge {w l : ℝ} (hw : 0 < w) (hwL : w ≤ L) (hl : 0 < l) (hlL : l ≤ L) :
    (∫ x, T001_112.boxFraction w l x ^ 2) ≤ ∫ x, capture (boxDensity L w) (arc L l) x ^ 2 ∧
      ((∫ x, capture (boxDensity L w) (arc L l) x ^ 2) = ∫ x, T001_112.boxFraction w l x ^ 2 ↔
        l + w ≤ L) := by
  rw [circle_box_integral hw hwL hl hlL]
  have h0 : 0 ≤ max (l + w - L) 0 := le_max_right _ _
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  rw [add_eq_left, div_eq_zero_iff, or_iff_left (by positivity), pow_eq_zero_iff three_ne_zero,
    max_eq_right_iff]
  exact ⟨fun h => by linarith, fun h => by linarith⟩

/-- Closed form on the circle for `0 < w ≤ L`, `0 < l ≤ L`. -/
theorem circle_box_closed {w l : ℝ} (hw : 0 < w) (hwL : w ≤ L) (hl : 0 < l) (hlL : l ≤ L) :
    ∫ x, capture (boxDensity L w) (arc L l) x ^ 2 =
      min l w ^ 2 * (l + w - 4 * min l w / 3) / w ^ 2 +
        max (l + w - L) 0 ^ 3 / (3 * w ^ 2) := by
  rw [circle_box_integral hw hwL hl hlL, T001_112.box_integral hw hl]

end WrappedBox

section LargeCircle

variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

/-- The reals that some integer multiple of `L` moves into `[0,l]`. -/
def window (L l : ℝ) : Set ℝ := {s | ∃ k : ℤ, s + k * L ∈ Icc 0 l}

/-- Probability that the displaced point falls in the window `[0,l]` modulo `L`. -/
def wrapped (L l x : ℝ) : ℝ := ρ.real {z | z + x ∈ window L l}

theorem window_measurable (L l : ℝ) : MeasurableSet (window L l) := by
  rw [show window L l = ⋃ k : ℤ, (fun s => s + k * L) ⁻¹' Icc 0 l by
    ext; simp only [window, mem_ofPred_eq, mem_iUnion, mem_preimage]]
  exact MeasurableSet.iUnion fun k => measurableSet_Icc.preimage (by fun_prop)

theorem window_periodic (L l s : ℝ) : s + L ∈ window L l ↔ s ∈ window L l := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by push_cast; convert hk using 1; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k - 1, by push_cast; convert hk using 1; ring⟩

omit [IsProbabilityMeasure ρ] in
theorem captured_eq (l x : ℝ) : T001_112.captured ρ l x = ρ.real {z | z + x ∈ Icc 0 l} := by
  rw [T001_112.captured]
  congr 1
  ext z
  simp only [mem_Icc, mem_ofPred_eq]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- The line value never exceeds the wrapped value. -/
theorem captured_le_wrapped (L l x : ℝ) : T001_112.captured ρ l x ≤ wrapped ρ L l x := by
  rw [captured_eq]
  exact measureReal_mono fun z hz => ⟨0, by simpa using hz⟩

/-- For `|x| ≤ L/2` with `L > 0`, the wrapped value exceeds the line value by at most the probability
of `|z| ≥ L/2 - l`. -/
theorem wrapped_sub_le {L l x : ℝ} (hL : 0 < L) (hx : |x| ≤ L / 2) :
    wrapped ρ L l x - T001_112.captured ρ l x ≤ ρ.real {z | L / 2 - l ≤ |z|} := by
  rw [captured_eq, sub_le_iff_le_add']
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  rintro z ⟨k, hk⟩
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  rcases lt_trichotomy k 0 with h | h | h
  · right
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have h2 : (k : ℝ) * L ≤ -L := by nlinarith
    have hl : 0 ≤ l := hk.1.trans hk.2
    exact le_trans (by linarith [hk.1]) (le_abs_self z)
  · left
    simpa [h] using hk
  · right
    have : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : L ≤ (k : ℝ) * L := by nlinarith
    exact le_trans (by linarith [hk.2]) (neg_le_abs z)

theorem tail_tendsto (l : ℝ) :
    Tendsto (fun L : ℝ => ρ.real {z | L / 2 - l ≤ |z|}) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => ρ.real (Icc (-(L / 2 - l - 1)) (L / 2 - l - 1))) atTop (𝓝 1) := by
    refine (T001_112.profile_tight ρ).comp ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      (tendsto_id.atTop_div_const two_pos))
  have h2 := h1.const_sub 1
  rw [sub_self] at h2
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun L => ?_) h2
  rw [← probReal_compl_eq_one_sub measurableSet_Icc]
  refine measureReal_mono fun z hz hz' => ?_
  have := abs_le.mpr hz'
  change L / 2 - l ≤ |z| at hz
  linarith

/-- For fixed `l`, the wrapped value converges to the line value uniformly on `[-L/2, L/2]` as
`L → ∞`, for every probability law of displacements. -/
theorem wrapped_uniform (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ x, |x| ≤ L / 2 → |wrapped ρ L l x - T001_112.captured ρ l x| < ε := by
  filter_upwards [(tail_tendsto ρ l).eventually_lt_const hε, eventually_gt_atTop 0] with L h h0 x hx
  rw [abs_of_nonneg (sub_nonneg.mpr (captured_le_wrapped ρ L l x))]
  exact (wrapped_sub_le ρ h0 hx).trans_lt h

theorem wrapped_measurable (L l : ℝ) : Measurable (wrapped ρ L l) := by
  have hs : MeasurableSet {q : ℝ × ℝ | q.2 + q.1 ∈ window L l} :=
    (window_measurable L l).preimage (by fun_prop)
  exact (measurable_measure_prodMk_left (ν := ρ) hs).ennreal_toReal

theorem captured_measurable (l : ℝ) : Measurable (T001_112.captured ρ l) := by
  have hs : MeasurableSet {q : ℝ × ℝ | q.2 + q.1 ∈ Icc 0 l} :=
    measurableSet_Icc.preimage (by fun_prop)
  rw [funext (captured_eq ρ l)]
  exact (measurable_measure_prodMk_left (ν := ρ) hs).ennreal_toReal

theorem wrapped_integrable (L l a b : ℝ) : IntegrableOn (wrapped ρ L l) (Ioc a b) :=
  Integrable.of_bound (wrapped_measurable ρ L l).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, wrapped, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

theorem indicator_congr {α β : Type*} {A : Set α} {B : Set β} {x : α} {y : β}
    (h : x ∈ A ↔ y ∈ B) :
    A.indicator (fun _ => (1 : ℝ)) x = B.indicator (fun _ => (1 : ℝ)) y := by
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, indicator_of_mem (h.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem fun hy => hx (h.mpr hy)]

theorem window_indicator_periodic (L l : ℝ) :
    Function.Periodic ((window L l).indicator fun _ => (1 : ℝ)) L :=
  fun s => indicator_congr (window_periodic L l s)

theorem window_ae {L l : ℝ} (hlL : l < L) : ∀ᵐ s : ℝ, s ∈ Ioc 0 L →
    (window L l).indicator (fun _ => (1 : ℝ)) s = (Ioc 0 l).indicator (fun _ => (1 : ℝ)) s := by
  have hn : ∀ᵐ s : ℝ, s ≠ L := by simp [ae_iff]
  filter_upwards [hn] with s hs h
  refine indicator_congr ⟨?_, fun h => ⟨0, by simpa using ⟨h.1.le, h.2⟩⟩⟩
  rintro ⟨k, hk⟩
  have h1 : s < L := lt_of_le_of_ne h.2 hs
  have k1 : -1 < (k : ℝ) := by
    by_contra! hn
    nlinarith [hk.1, h.1]
  have k2 : (k : ℝ) < 1 := by
    by_contra! hn
    nlinarith [hk.2, h.1]
  have : k = 0 := by
    have a1 : -1 < k := by exact_mod_cast k1
    have a2 : k < 1 := by exact_mod_cast k2
    omega
  rw [this] at hk
  exact ⟨h.1, by simpa using hk.2⟩

/-- For `0 ≤ l < L` and `h` of period `L`, integrating `h` over the window in any interval of length `L`
gives the integral over `(0,l]`. -/
theorem window_fold {L l : ℝ} (hl : 0 ≤ l) (hlL : l < L) {h : ℝ → ℝ} (hp : Function.Periodic h L)
    (a : ℝ) : ∫ s in a..a + L, (window L l).indicator (fun _ => (1 : ℝ)) s * h s =
      ∫ s in Ioc 0 l, h s := by
  have hq : Function.Periodic (fun s => (window L l).indicator (fun _ => (1 : ℝ)) s * h s) L :=
    fun s => by simp only [window_indicator_periodic L l s, hp s]
  rw [hq.intervalIntegral_add_eq a 0, zero_add, intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_ae (g := (Ioc 0 l).indicator h) measurableSet_Ioc,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_right hlL.le)]
  filter_upwards [window_ae hlL] with s hs h
  rw [hs h]
  by_cases hx : s ∈ Ioc 0 l
  · rw [indicator_of_mem hx, indicator_of_mem hx, one_mul]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

theorem window_length {L l : ℝ} (hl : 0 ≤ l) (hlL : l < L) (a : ℝ) :
    ∫ s in a..a + L, (window L l).indicator (fun _ => (1 : ℝ)) s = l := by
  have h := window_fold hl hlL (h := fun _ => 1) (fun _ => rfl) a
  simp only [mul_one] at h
  rw [h, setIntegral_const, Real.volume_real_Ioc_of_le hl]
  simp

omit [IsProbabilityMeasure ρ] in
theorem wrapped_eq_integral (L l x : ℝ) :
    wrapped ρ L l x = ∫ z, (window L l).indicator (fun _ => (1 : ℝ)) (z + x) ∂ρ := by
  change ρ.real ((fun z => z + x) ⁻¹' window L l) = _
  rw [← integral_indicator_one ((window_measurable L l).preimage (measurable_add_const x))]
  rfl

omit [IsProbabilityMeasure ρ] in
theorem captured_eq_integral (l x : ℝ) :
    T001_112.captured ρ l x = ∫ z, (Icc 0 l).indicator (fun _ => (1 : ℝ)) (z + x) ∂ρ := by
  rw [captured_eq]
  change ρ.real ((fun z => z + x) ⁻¹' Icc 0 l) = _
  rw [← integral_indicator_one (measurableSet_Icc.preimage (measurable_add_const x))]
  rfl

theorem indicator_le_one (A : Set ℝ) (s : ℝ) : ‖A.indicator (fun _ => (1 : ℝ)) s‖ ≤ 1 := by
  by_cases h : s ∈ A
  · rw [indicator_of_mem h, norm_one]
  · rw [indicator_of_notMem h, norm_zero]
    exact zero_le_one

/-- For `0 ≤ l < L` the integral of the wrapped value over any interval of length `L` is `l`. -/
theorem wrapped_integral {L l : ℝ} (hl : 0 ≤ l) (hlL : l < L) (a : ℝ) :
    ∫ x in Ioc a (a + L), wrapped ρ L l x = l := by
  simp only [wrapped_eq_integral]
  rw [integral_integral_swap]
  · have e2 (z : ℝ) :
        ∫ x in Ioc a (a + L), (window L l).indicator (fun _ => (1 : ℝ)) (z + x) = l := by
      rw [← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_comp_add_left
          (fun s => (window L l).indicator (fun _ => (1 : ℝ)) s),
        ← add_assoc, window_length hl hlL]
    simp [e2]
  · refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun q => indicator_le_one _ _)
    exact ((measurable_const.indicator (window_measurable L l)).comp
      (measurable_snd.add measurable_fst)).aestronglyMeasurable

/-- For `l ≥ 0`, the mass of the line function outside `(-L/2, L/2]`. -/
def outside (L l : ℝ) : ℝ := l - ∫ x in Ioc (-(L / 2)) (L / 2), T001_112.captured ρ l x

/-- For fixed `l ≥ 0` the outside mass is nonnegative and tends to zero. -/
theorem outside_tendsto {l : ℝ} (hl : 0 ≤ l) :
    (∀ L, 0 ≤ outside ρ L l) ∧ Tendsto (fun L => outside ρ L l) atTop (𝓝 0) := by
  obtain ⟨hi, hv⟩ := T001_112.captured_integral ρ hl
  constructor
  · intro L
    rw [outside, sub_nonneg]
    exact (setIntegral_le_integral hi (Eventually.of_forall fun _ => measureReal_nonneg)).trans_eq hv
  · have h : Tendsto (fun L : ℝ => ∫ x in -(L / 2)..L / 2, T001_112.captured ρ l x) atTop (𝓝 l) := by
      have h2 := tendsto_id.atTop_div_const (two_pos : (0 : ℝ) < 2)
      have := intervalIntegral_tendsto_integral hi (tendsto_neg_atTop_atBot.comp h2) h2
      rwa [hv] at this
    have h3 := h.const_sub l
    rw [sub_self] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with L hL
    rw [outside, intervalIntegral.integral_of_le (by linarith)]

/-- Let `0 ≤ l < L` and let `F` be measurable with `F 0 = 0` and Lipschitz constant `C` on `[0,1]`.
Replacing the wrapped value on one period by the line value on the whole line changes the integral of
`F` by at most `2C` times the outside mass. -/
theorem wrapped_functional {L l C : ℝ} (hl : 0 ≤ l) (hlL : l < L) {F : ℝ → ℝ} (hF : Measurable F)
    (h0 : F 0 = 0) (hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |F u - F v| ≤ C * |u - v|) :
    |(∫ x in Ioc (-(L / 2)) (L / 2), F (wrapped ρ L l x)) - ∫ x, F (T001_112.captured ρ l x)| ≤
      2 * C * outside ρ L l := by
  obtain ⟨hi, hv⟩ := T001_112.captured_integral ρ hl
  obtain ⟨I, hI⟩ : ∃ I, I = Ioc (-(L / 2)) (L / 2) := ⟨_, rfl⟩
  have mI : MeasurableSet I := by rw [hI]; exact measurableSet_Ioc
  have p1 (x : ℝ) : T001_112.captured ρ l x ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have q1 (x : ℝ) : wrapped ρ L l x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have fb (x : ℝ) : |F (T001_112.captured ρ l x)| ≤ C * T001_112.captured ρ l x := by
    have := hC _ (p1 x) 0 (by simp)
    rwa [h0, sub_zero, sub_zero, abs_of_nonneg (p1 x).1] at this
  have fi : Integrable fun x => F (T001_112.captured ρ l x) :=
    (hi.const_mul C).mono' (hF.comp (captured_measurable ρ l)).aestronglyMeasurable
      (Eventually.of_forall fb)
  have wi : IntegrableOn (wrapped ρ L l) I := by rw [hI]; exact wrapped_integrable ρ L l _ _
  have gi : IntegrableOn (fun x => F (wrapped ρ L l x)) I := by
    refine (wi.const_mul C).mono' (hF.comp (wrapped_measurable ρ L l)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have := hC _ (q1 x) 0 (by simp)
    rwa [h0, sub_zero, sub_zero, abs_of_nonneg (q1 x).1] at this
  have w1 : ∫ x in I, wrapped ρ L l x = l := by
    have := wrapped_integral ρ hl hlL (-(L / 2))
    rwa [show -(L / 2) + L = L / 2 by ring, ← hI] at this
  have o1 : outside ρ L l = l - ∫ x in I, T001_112.captured ρ l x := by rw [outside, hI]
  have b1 : |∫ x in I, (F (wrapped ρ L l x) - F (T001_112.captured ρ l x))| ≤ C * outside ρ L l := by
    have o2 : outside ρ L l = (∫ x in I, wrapped ρ L l x) -
        ∫ x in I, T001_112.captured ρ l x := by rw [o1, w1]
    rw [o2, ← integral_sub wi hi.integrableOn, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (f := fun x => F (wrapped ρ L l x) - F (T001_112.captured ρ l x)) ((wi.sub hi.integrableOn).const_mul C)
      (Eventually.of_forall fun x => ?_)
    have := hC _ (q1 x) _ (p1 x)
    rwa [abs_of_nonneg (sub_nonneg.mpr (captured_le_wrapped ρ L l x))] at this
  have b2 : |∫ x in Iᶜ, F (T001_112.captured ρ l x)| ≤ C * outside ρ L l := by
    have h2 := integral_add_compl mI hi
    rw [hv] at h2
    have h3 : outside ρ L l = ∫ x in Iᶜ, T001_112.captured ρ l x := by rw [o1]; linarith
    rw [h3, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (f := fun x => F (T001_112.captured ρ l x))
      (hi.integrableOn.const_mul C) (Eventually.of_forall fb)
  rw [integral_sub gi fi.integrableOn] at b1
  rw [← hI, ← integral_add_compl mI fi]
  calc _ = |((∫ x in I, F (wrapped ρ L l x)) - ∫ x in I, F (T001_112.captured ρ l x)) -
        ∫ x in Iᶜ, F (T001_112.captured ρ l x)| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- For a fixed probability law of displacements and fixed `l ≥ 0`, the integral of the squared wrapped
value over one period tends to the integral on the line as `L → ∞`. No moment or density is needed. -/
theorem wrapped_sq_tendsto {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun L : ℝ => ∫ x in Ioc (-(L / 2)) (L / 2), wrapped ρ L l x ^ 2) atTop
      (𝓝 (∫ x, T001_112.captured ρ l x ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (outside_tendsto ρ hl).2.const_mul (2 * 2)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop l] with L hL
  refine wrapped_functional ρ hl hL (F := fun u => u ^ 2) (by fun_prop) (by norm_num)
    fun u hu v hv => ?_
  rw [show u ^ 2 - v ^ 2 = (u + v) * (u - v) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith [hu.1, hv.1])]
  linarith [hu.2, hv.2]

/-- For a fixed probability law of displacements and fixed `l ≥ 0`, for all real `κ` and `t`, the function `phi` of the wrapped value on one
period tends to `phi` of the line value with Lebesgue measure on the line. -/
theorem wrapped_phi_tendsto {l : ℝ} (hl : 0 ≤ l) (κ t : ℝ) :
    Tendsto (fun L : ℝ => T001_112.phi (volume.restrict (Ioc (-(L / 2)) (L / 2)))
      (wrapped ρ L l) κ t) atTop (𝓝 (T001_112.phi volume (T001_112.captured ρ l) κ t)) := by
  unfold T001_112.phi
  refine (Real.continuous_exp.tendsto _).comp (Tendsto.const_mul _ ?_)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (outside_tendsto ρ hl).2.const_mul (2 * |t|)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop l] with L hL
  refine wrapped_functional ρ hl hL (F := fun u => Real.cos (t * u) - 1) (by fun_prop) (by simp)
    fun u _ v _ => ?_
  rw [sub_sub_sub_cancel_right, ← abs_mul, mul_sub]
  exact Real.abs_cos_sub_cos_le _ _

omit [IsProbabilityMeasure ρ] in
theorem wrapped_periodic (L l : ℝ) : Function.Periodic (wrapped ρ L l) L := fun x => by
  rw [wrapped, wrapped]
  congr 1
  ext z
  change z + (x + L) ∈ window L l ↔ z + x ∈ window L l
  rw [← add_assoc, window_periodic]

/-- For `0 ≤ l < L`, the integral on the line of the line value times the wrapped value equals the
integral of the squared wrapped value over one period. -/
theorem cross_integral {L l : ℝ} (hl : 0 ≤ l) (hlL : l < L) :
    Integrable (fun x => T001_112.captured ρ l x * wrapped ρ L l x) ∧
      ∫ x, T001_112.captured ρ l x * wrapped ρ L l x =
        ∫ x in Ioc (-(L / 2)) (L / 2), wrapped ρ L l x ^ 2 := by
  obtain ⟨hi, hv⟩ := T001_112.captured_integral ρ hl
  have mq := wrapped_measurable ρ L l
  have q1 (x : ℝ) : ‖wrapped ρ L l x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, wrapped, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have i0 : Integrable (fun x => T001_112.captured ρ l x * wrapped ρ L l x) :=
    hi.mul_bdd (c := 1) mq.aestronglyMeasurable (Eventually.of_forall q1)
  refine ⟨i0, ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun x z =>
    (Icc 0 l).indicator (fun _ => (1 : ℝ)) (z + x) * wrapped ρ L l x := ⟨_, rfl⟩
  have mf : AEStronglyMeasurable (Function.uncurry f) (volume.prod ρ) := by
    rw [hf]
    exact (((measurable_const.indicator measurableSet_Icc).comp
      (measurable_snd.add measurable_fst)).mul (mq.comp measurable_fst)).aestronglyMeasurable
  have inner (x : ℝ) : ∫ z, f x z ∂ρ = T001_112.captured ρ l x * wrapped ρ L l x := by
    rw [hf, integral_mul_const, captured_eq_integral]
  have f0 (x z : ℝ) : 0 ≤ f x z := by
    rw [hf]
    exact mul_nonneg (indicator_nonneg (fun _ _ => (zero_le_one : (0 : ℝ) ≤ 1)) _) measureReal_nonneg
  have i2 : Integrable (Function.uncurry f) (volume.prod ρ) := by
    rw [integrable_prod_iff mf]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun z => ?_)
      · rw [hf]
        have mg : Measurable fun z => (Icc 0 l).indicator (fun _ => (1 : ℝ)) (z + x) *
            wrapped ρ L l x :=
          ((measurable_const.indicator measurableSet_Icc).comp (measurable_add_const x)).mul_const _
        exact mg.aestronglyMeasurable
      · change ‖f x z‖ ≤ 1
        rw [hf, norm_mul]
        exact (mul_le_mul (indicator_le_one _ _) (q1 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · refine i0.congr (Eventually.of_forall fun x => ?_)
      change _ = ∫ z, ‖f x z‖ ∂ρ
      simp only [Real.norm_of_nonneg (f0 x _), inner]
  have line (z : ℝ) : ∫ x, f x z = ∫ s in Ioc 0 l, wrapped ρ L l (s - z) := by
    have h := integral_add_left_eq_self (μ := volume)
      (fun s => (Icc 0 l).indicator (fun _ => (1 : ℝ)) s * wrapped ρ L l (s - z)) z
    simp only [add_sub_cancel_left] at h
    rw [hf]
    simp only
    rw [h, ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hx : s ∈ Icc 0 l
    · simp only [indicator_of_mem hx, one_mul]
    · simp only [indicator_of_notMem hx, zero_mul]
  have circ (z : ℝ) : ∫ x in Ioc (-(L / 2)) (L / 2),
      (window L l).indicator (fun _ => (1 : ℝ)) (z + x) * wrapped ρ L l x =
        ∫ s in Ioc 0 l, wrapped ρ L l (s - z) := by
    have hp : Function.Periodic (fun s => wrapped ρ L l (s - z)) L := fun s => by
      simp only
      rw [show s + L - z = s - z + L by ring, wrapped_periodic]
    rw [← window_fold hl hlL hp (z + -(L / 2)), show z + -(L / 2) + L = z + L / 2 by ring,
      ← intervalIntegral.integral_comp_add_left (fun s => (window L l).indicator
        (fun _ => (1 : ℝ)) s * wrapped ρ L l (s - z)), intervalIntegral.integral_of_le (by linarith)]
    simp only [add_sub_cancel_left]
  calc ∫ x, T001_112.captured ρ l x * wrapped ρ L l x = ∫ x, ∫ z, f x z ∂ρ := by simp only [inner]
    _ = ∫ z, (∫ x, f x z) ∂ρ := integral_integral_swap i2
    _ = ∫ z, (∫ x in Ioc (-(L / 2)) (L / 2),
        (window L l).indicator (fun _ => (1 : ℝ)) (z + x) * wrapped ρ L l x) ∂ρ := by
      simp only [line, circ]
    _ = ∫ x in Ioc (-(L / 2)) (L / 2), (∫ z,
        (window L l).indicator (fun _ => (1 : ℝ)) (z + x) * wrapped ρ L l x ∂ρ) := by
      refine (integral_integral_swap ?_).symm
      refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun q => ?_)
      · exact (((measurable_const.indicator (window_measurable L l)).comp
          (measurable_snd.add measurable_fst)).mul (mq.comp measurable_fst)).aestronglyMeasurable
      · simp only [Function.uncurry, norm_mul]
        exact (mul_le_mul (indicator_le_one _ _) (q1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp only [integral_mul_const, ← wrapped_eq_integral, sq]

/-- For `0 ≤ l < L`, the integral of the squared wrapped value over one period is at least the
integral of the squared line value on the line. -/
theorem line_sq_le_wrapped {L l : ℝ} (hl : 0 ≤ l) (hlL : l < L) :
    ∫ x, T001_112.captured ρ l x ^ 2 ≤ ∫ x in Ioc (-(L / 2)) (L / 2), wrapped ρ L l x ^ 2 := by
  obtain ⟨h1, h2⟩ := cross_integral ρ hl hlL
  rw [← h2]
  refine integral_mono (T001_112.captured_sq_integrable ρ hl) h1 fun x => ?_
  simp only [sq]
  exact mul_le_mul_of_nonneg_left (captured_le_wrapped ρ L l x) measureReal_nonneg

omit [IsProbabilityMeasure ρ] in
/-- Relation to `T001_128.capture`, for `L > 0`. If the law of displacements modulo `L` has density `g` on the
circle, integrable and nonnegative almost everywhere, the wrapped value is the capture of `g` by the
image of `[0,l]`. -/
theorem wrapped_eq_capture {L : ℝ} [Fact (0 < L)] {g : AddCircle L → ℝ} (hg : Integrable g)
    (h0 : 0 ≤ᵐ[volume] g)
    (hd : ρ.map (fun z : ℝ => (z : AddCircle L)) = volume.withDensity fun y => ENNReal.ofReal (g y))
    (l x : ℝ) :
    wrapped ρ L l x = capture g ((fun s : ℝ => (s : AddCircle L)) '' Icc 0 l) (x : AddCircle L) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (fun s : ℝ => (s : AddCircle L)) '' Icc 0 l := ⟨_, rfl⟩
  have mA : MeasurableSet A := by
    rw [hA]
    exact (isCompact_Icc.image (AddCircle.continuous_mk' L)).isClosed.measurableSet
  have memA (s : ℝ) : (s : AddCircle L) ∈ A ↔ s ∈ window L l := by
    rw [hA]
    constructor
    · rintro ⟨r, hr, h⟩
      have h2 : ((r - s : ℝ) : AddCircle L) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact h
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff L).mp h2
      rw [zsmul_eq_mul] at hk
      exact ⟨k, by rwa [hk, add_sub_cancel]⟩
    · rintro ⟨k, hk⟩
      refine ⟨_, hk, ?_⟩
      have h2 : ((k * L : ℝ) : AddCircle L) = 0 := (AddCircle.coe_eq_zero_iff L).mpr ⟨k, by simp⟩
      change ((s + k * L : ℝ) : AddCircle L) = s
      rw [AddCircle.coe_add, h2, add_zero]
  obtain ⟨B, hB⟩ : ∃ B : Set (AddCircle L), B = (fun z => z + (x : AddCircle L)) ⁻¹' A := ⟨_, rfl⟩
  have mB : MeasurableSet B := by rw [hB]; exact mA.preimage (measurable_add_const _)
  have c1 : capture g A (x : AddCircle L) = ∫ z in B, g z := by
    rw [capture, ← integral_indicator mA, ← integral_indicator mB,
      ← integral_sub_right_eq_self (B.indicator g) (x : AddCircle L)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : y - (x : AddCircle L) ∈ B ↔ y ∈ A := by rw [hB, mem_preimage, sub_add_cancel]
    by_cases hy : y ∈ A
    · simp only [indicator_of_mem hy, indicator_of_mem (this.mpr hy)]
    · simp only [indicator_of_notMem hy, indicator_of_notMem fun h => hy (this.mp h)]
  rw [← hA, c1, integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae h0)
    hg.integrableOn.aestronglyMeasurable, ← withDensity_apply _ mB, ← hd,
    Measure.map_apply (AddCircle.measurable_mk') mB, wrapped, measureReal_def]
  congr 2
  ext z
  rw [mem_preimage, hB, mem_preimage, ← AddCircle.coe_add, memA]
  rfl

end LargeCircle

def exists_law_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.exists_law"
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

def law_unique_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.law_unique"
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

def exists_law_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.exists_law_iff"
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

def second_moment_finite_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.second_moment_finite"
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

def law_moments_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.law_moments"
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

def law_lattice_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.law_lattice_iff"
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

def law_integer_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.law_integer_iff"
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

def capture_law_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.capture_law"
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

def capture_box_wrapped_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.capture_box_wrapped"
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

def circle_box_integral_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.circle_box_integral"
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

def circle_box_ge_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.circle_box_ge"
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

def circle_box_closed_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.circle_box_closed"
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

def wrapped_eq_capture_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.wrapped_eq_capture"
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

def wrapped_uniform_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.wrapped_uniform"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def wrapped_integral_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.wrapped_integral"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def wrapped_functional_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.wrapped_functional"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def wrapped_sq_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.wrapped_sq_tendsto"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def wrapped_phi_tendsto_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.wrapped_phi_tendsto"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

def line_sq_le_wrapped_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_137.line_sq_le_wrapped"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"Jorge-Alda", "claude-opus-5-6", .medium⟩

end LeanHEP.Topics.StrongCP.Extensions.T001_137
