import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import LeanHEP.Topics.StrongCP.Extensions.T001_137
import Mathlib.MeasureTheory.Measure.LevyConvergence
import LeanHEP.Common.Provenance

/-!
# Integer probability and moments of the captured-charge law

Ai:2024cnp, cpconservation.tex line 606, and Ai:2020ptm, CPlimits.tex line 1961 and
lines 2039–2046. The random variable here is defined by a symmetric characteristic
function for a prescribed overlap profile. The comparison with a finite subvolume
concerns this model.

For a fixed dimension d ≥ 1 and 0 < w ≤ l, the cube formulas distinguish the probability
of an integer result from the characteristic function at one full turn. The line
construction uses an arbitrary probability distribution of displacements, l ≥ 0 and
nonnegative intensity. The periodized-density calculation uses circle arc length.

@arossia94 | gpt-6.2-astra | ultra
-/
open Filter MeasureTheory ProbabilityTheory Topology Set LeanHEP LeanHEP.Topics.StrongCP.Extensions
open scoped ENNReal NNReal
noncomputable section
namespace LeanHEP.Topics.StrongCP.Extensions.T001_145


open T001_137

def turn (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

theorem turn_norm (x : ℝ) : ‖turn x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem turn_eq_one (x : ℝ) : turn x = 1 ↔ x ∈ range ((↑) : ℤ → ℝ) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    change (Complex.exp (↑(2*Real.pi*x) * Complex.I)).re = (1:ℂ).re at hr
    rw [Complex.exp_ofReal_mul_I_re] at hr
    obtain ⟨z,hz⟩ := (T001_112.cos_full_turn x).mp hr
    exact ⟨z,hz.symm⟩
  · rintro ⟨z,rfl⟩
    unfold turn
    push_cast
    convert Complex.exp_int_mul_two_pi_mul_I z using 2
    ring

def turnAverage (N : ℕ) (x : ℝ) : ℂ := (N:ℝ)⁻¹ • ∑ j ∈ Finset.range N, turn x ^ j

theorem turnAverage_bound (N : ℕ) (x : ℝ) : ‖turnAverage N x‖ ≤ 1 := by
  by_cases hn : N = 0
  · simp [turnAverage, hn]
  rw [turnAverage, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_sum_le (Finset.range N) (fun j => turn x ^ j)
  simp only [norm_pow, turn_norm, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
  calc (N:ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, turn x ^ j‖ ≤ (N:ℝ)⁻¹ * N :=
          mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn)

theorem turnAverage_tendsto (x : ℝ) :
    Tendsto (fun n => turnAverage n x) atTop
      (𝓝 ((range ((↑) : ℤ → ℝ)).indicator (fun _ => (1:ℂ)) x)) := by
  classical
  by_cases hx : x ∈ range ((↑) : ℤ → ℝ)
  · rw [indicator_of_mem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [turnAverage, (turn_eq_one x).2 hx, Complex.real_smul, hn.ne']
  rw [indicator_of_notMem hx]
  have hw : turn x ≠ 1 := fun h => hx ((turn_eq_one x).1 h)
  have hc : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * (2/‖turn x-1‖)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (2/‖turn x-1‖)
  apply squeeze_zero_norm _ hc
  intro n
  rw [turnAverage, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), geom_sum_eq hw, norm_div]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (by positivity)
  exact (norm_sub_le _ _).trans_eq (by norm_num [norm_pow,turn_norm])

/-- The probability of an integer value is the limit of the characteristic function
along the full-turn harmonics whenever that sequence has a real limit. -/
theorem integer_mass_of_harmonics {ν : Measure ℝ} [IsProbabilityMeasure ν] {C : ℝ}
    (h : Tendsto (fun n : ℕ => charFun ν (2*Real.pi*n)) atTop (𝓝 (C:ℂ))) :
    ν.real (range ((↑) : ℤ → ℝ)) = C := by
  classical
  let A := range ((↑) : ℤ → ℝ)
  have mA : MeasurableSet A := (Set.countable_range _).measurableSet
  have ht (x : ℝ) (n : ℕ) : turn x ^ n = Complex.exp (↑(2*Real.pi*n) * ↑x * Complex.I) := by
    rw [turn, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hint (n : ℕ) : Integrable (fun x => turn x^n) ν := by
    apply Integrable.of_bound (by unfold turn; fun_prop) 1
    exact .of_forall fun x => le_of_eq (by simp [norm_pow,turn_norm])
  have hd := tendsto_integral_of_dominated_convergence (μ := ν) (F := turnAverage)
    (f := A.indicator (fun _ => (1:ℂ))) (fun _ => (1:ℝ))
    (fun n => by unfold turnAverage turn; fun_prop) (integrable_const _)
    (fun n => .of_forall (turnAverage_bound n)) (.of_forall turnAverage_tendsto)
  have he (n : ℕ) : (∫ x, turnAverage n x ∂ν) = (n:ℝ)⁻¹ • ∑ j ∈ Finset.range n, charFun ν (2*Real.pi*j) := by
    unfold turnAverage
    rw [integral_smul, integral_finsetSum _ (fun j _ => hint j)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [charFun_apply_real]
    exact integral_congr_ae (.of_forall (fun x => ht x j))
  have hi : ∫ x, A.indicator (fun _ => (1:ℂ)) x ∂ν = (ν.real A:ℂ) := by
    rw [integral_indicator mA, setIntegral_const, Complex.real_smul, mul_one]
  rw [hi] at hd
  exact_mod_cast tendsto_nhds_unique (hd.congr he) h.cesaro_smul

/-- A finite intensity measure allows arbitrary measurable real jumps. If the intensity
coefficient is negative, every jump must vanish almost everywhere. -/
theorem unrestricted_law_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} {κ : ℝ} (hp : Measurable p) :
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) ↔ 0 ≤ κ ∨ p =ᵐ[μ] 0 := by
  constructor
  · rintro ⟨ν,hν,h⟩
    by_cases hk : 0 ≤ κ
    · exact Or.inl hk
    right
    have hz (t : ℝ) : ∀ᵐ x ∂μ, Real.cos (t * p x) = 1 := by
      have hbound := norm_charFun_le_one (μ := ν) t
      rw [h, Complex.norm_real, Real.norm_eq_abs, T001_112.phi, abs_of_pos (Real.exp_pos _),
        Real.exp_le_one_iff] at hbound
      have hi := (integrable_const (1:ℝ) (μ := μ)).sub (cos_integrable hp t)
      have hh : (∫ x, Real.cos (t*p x)-1 ∂μ) = -∫ x, 1-Real.cos (t*p x) ∂μ := by rw [← integral_neg]; simp
      rw [hh] at hbound
      have hn := integral_nonneg (μ := μ) (fun x => sub_nonneg.mpr (Real.cos_le_one (t*p x)))
      have ht : ∫ x, 1-Real.cos (t*p x) ∂μ = 0 := by nlinarith
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (Real.cos_le_one (t*p x))) hi).1 ht] with x hx
      change 1-Real.cos (t*p x) = 0 at hx
      linarith
    filter_upwards [ae_all_iff.2 (fun n : ℕ => hz (1/(n+1)))] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |p x|
    have hp' : |(1/((n:ℝ)+1))*p x| < 1 := by
      rw [one_div_mul_eq_div, abs_div, abs_of_pos (show 0 < (n:ℝ)+1 by positivity), div_lt_one (by positivity)]
      linarith
    have hy := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [(abs_lt.mp hp').1,Real.pi_gt_three])
      (by linarith [(abs_lt.mp hp').2,Real.pi_gt_three])).1 (hx n)
    exact (mul_eq_zero.mp hy).resolve_left (by positivity)
  · rintro (hk|hz)
    · exact exists_law hp hk
    · exact (exists_law_iff hp (hz.mono fun x hx => by simp [hx])).2 (Or.inr hz)

theorem compound_identification {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} {κ : ℝ} (hμ : μ ≠ 0) (hp : Measurable p) (hκ : 0 ≤ κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    ν = compound (Real.toNNReal (2*κ*μ.real univ)) (jumpLaw μ p) := by
  let := jumpLaw_prob hμ hp
  have hM : 0 < μ.real univ := ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  apply law_unique h
  funext t
  rw [compound_charFun, jumpLaw_charFun hp, T001_112.phi, integral_sub (cos_integrable hp t)
    (integrable_const 1), integral_const, smul_eq_mul, mul_one, Complex.ofReal_exp]
  congr 1
  rw [Real.coe_toNNReal _ (by positivity), ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  congr 1
  field_simp

/-- With a positive coefficient and finite intensity measure the one-jump component
forces the square of the jump to be integrable whenever the law has finite variance. -/
theorem square_integrable_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {p : X → ℝ} {κ : ℝ} (hp : Measurable p) (hκ : 0 < κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ))
    (hf : MemLp id 2 ν) : Integrable (fun x => p x^2) μ := by
  by_cases hμ : μ = 0
  · rw [hμ]
    exact integrable_zero_measure
  let := jumpLaw_prob hμ hp
  let r := Real.toNNReal (2*κ*μ.real univ)
  have hM : 0 < μ.real univ := ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  have hr : 0 < (r:ℝ) := by rw [show (r:ℝ) = 2*κ*μ.real univ from Real.coe_toNNReal _ (by positivity)]; positivity
  have hi : Integrable (fun z : ℝ => z^2) ν := (memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (id : ℝ → ℝ) ν)).1 hf
  rw [compound_identification hμ hp hκ.le h] at hi
  change Integrable _ (compound r (jumpLaw μ p)) at hi
  let W := fun n : ℕ => ENNReal.ofReal (Real.exp (-(r:ℝ)) * (r:ℝ)^n / n.factorial)
  have h1 : Integrable (fun z : ℝ => z^2) (W 1 • convPow (jumpLaw μ p) 1) :=
    hi.mono_measure (Measure.le_sum (fun n => W n • convPow (jumpLaw μ p) n) 1)
  have hw : W 1 ≠ 0 := by
    change ENNReal.ofReal _ ≠ 0
    exact (ENNReal.ofReal_pos.mpr (by simp; positivity)).ne'
  have hj := (integrable_smul_measure hw (by exact ENNReal.ofReal_ne_top)).1 h1
  have hh : Integrable (fun z : ℝ => z^2) (jumpLaw μ p) := by simpa [convPow] using hj
  have hμu : μ univ ≠ 0 := by simpa using hμ
  have hv : (2 * μ univ) ≠ 0 := mul_ne_zero two_ne_zero hμu
  have ht : (2 * μ univ) ≠ ∞ := by finiteness
  have hm := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr hv)).1 hh
  exact hm.left_of_add_measure.comp_aemeasurable hp.aemeasurable

/-- Complete second-moment test for any finite-measure realization, including zero
intensity, where the law is the point mass at zero for any measurable jump function. -/
theorem law_memLp_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} {κ : ℝ} (hp : Measurable p) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    MemLp id 2 ν ↔ κ = 0 ∨ Integrable (fun x => p x^2) μ := by
  constructor
  · intro hm
    rcases lt_trichotomy κ 0 with hk|hk|hk
    · obtain hk' | hz := (unrestricted_law_iff hp).1 ⟨ν,inferInstance,h⟩
      · exact (hk.not_ge hk').elim
      · exact Or.inr ((integrable_zero _ _ _).congr (hz.mono fun x hx => by simp [hx]))
    · exact Or.inl hk
    · exact Or.inr (square_integrable_of_memLp hp hk h hm)
  · rintro (rfl|hi)
    · have he : ν = Measure.dirac 0 := by
        apply law_unique h
        funext t
        simp [T001_112.phi, charFun_dirac]
      rw [he]
      exact memLp_dirac (by simp)
    · exact second_moment_finite hp hi h

/-- The box overlap factorizes into the overlaps in each coordinate. -/
def cubeFraction (d : ℕ) (w l : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, T001_112.boxFraction w l (x i)

/-- The cosine transform for a product of `j` independent uniform fractions. -/
def rampCos : ℕ → ℝ → ℝ
  | 0, t => Real.cos t
  | j+1, t => ∫ u in (0:ℝ)..1, rampCos j (t*u)

theorem rampCos_continuous (j : ℕ) : Continuous (rampCos j) := by
  induction j with
  | zero => exact Real.continuous_cos
  | succ j ih =>
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun t u => rampCos j (t*u)) (ih.comp (continuous_fst.mul continuous_snd)) 0 1

theorem abs_rampCos_le (j : ℕ) (t : ℝ) : |rampCos j t| ≤ 1 := by
  induction j generalizing t with
  | zero => exact Real.abs_cos_le_one t
  | succ j ih =>
    rw [rampCos, ← Real.norm_eq_abs]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => rampCos j (t*x)) (C := (1:ℝ)) (a := 0) (b := 1)
      (fun x _ => by simpa using ih (t*x))

theorem rampCos_one {t : ℝ} (ht : t ≠ 0) : rampCos 1 t = Real.sin t / t := by
  simp only [rampCos, intervalIntegral.integral_comp_mul_left Real.cos ht,
    mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]

theorem rampCos_lt_one (j : ℕ) {t : ℝ} (ht : 0 < t) : rampCos (j+1) t < 1 := by
  induction j generalizing t with
  | zero =>
    rw [rampCos_one ht.ne', div_lt_iff₀ ht, one_mul]
    exact Real.sin_lt ht
  | succ j ih =>
    have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (f := fun u => rampCos (j+1) (t*u)) (g := fun _ => (1:ℝ)) zero_lt_one
      (((rampCos_continuous _).comp (continuous_const.mul continuous_id)).continuousOn)
      continuousOn_const (fun x _ => (le_abs_self _).trans (abs_rampCos_le _ _))
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using ih ht⟩
    simpa [rampCos, -Nat.reduceAdd] using h

theorem rampCos_tendsto_zero (j : ℕ) :
    Tendsto (rampCos (j+1)) atTop (𝓝 0) := by
  induction j with
  | zero =>
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [rampCos_one ht.ne', Real.norm_eq_abs, abs_div, abs_of_pos ht, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ht.le
  | succ j ih =>
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := 1) (f := fun _ => (0:ℝ))
      (F := fun t u => rampCos (j+1) (t*u)) (fun _ => (1:ℝ))
      (.of_forall fun t => ((rampCos_continuous _).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (.of_forall fun t => .of_forall fun u _ => abs_rampCos_le _ _)
      intervalIntegrable_const
      (.of_forall fun u hu => ih.comp (tendsto_id.atTop_mul_const
        (show 0 < u by simpa using hu.1)))
    change Tendsto (fun n : ℝ => ∫ x in (0:ℝ)..1, rampCos (j+1) (n*x)) _ _
    simpa only [intervalIntegral.integral_zero] using h


/-- Each coordinate contributes either its central interval of length `a` or
its two ramps of total length `b`. The index counts the ramps already selected. -/
def cubeStrata (a b : ℝ) (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => v j
  | n+1, j => a*cubeStrata a b v n j + b*cubeStrata a b v n (j+1)

theorem cubeStrata_const (a b c : ℝ) (d j : ℕ) :
    cubeStrata a b (fun _ => c) d j = (a+b)^d*c := by
  induction d generalizing j with
  | zero => simp [cubeStrata]
  | succ d ih => simp only [cubeStrata, ih, pow_succ]; ring

theorem cubeStrata_step (a b c e : ℝ) (d : ℕ) :
    cubeStrata a b (fun j => if j = 0 then c else e) d 0 =
      a^d*(c-e)+(a+b)^d*e := by
  have hh (n j : ℕ) :
      cubeStrata a b (fun i => if i = 0 then c else e) n (j+1) = (a+b)^n*e := by
    induction n generalizing j with
    | zero => simp [cubeStrata]
    | succ n ih => simp only [cubeStrata, ih, pow_succ]; ring
  induction d with
  | zero => simp [cubeStrata]
  | succ d ih => simp only [cubeStrata, ih, hh, pow_succ]; ring

theorem cubeStrata_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : ℕ → ℝ} (d j : ℕ) (h : ∀ i, j ≤ i → i ≤ j+d → f i ≤ g i) :
    cubeStrata a b f d j ≤ cubeStrata a b g d j := by
  induction d generalizing j with
  | zero => exact h j le_rfl le_rfl
  | succ d ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih j (fun i hi hj => h i hi (by omega))) ha)
      (mul_le_mul_of_nonneg_left (ih (j+1) (fun i hi hj => h i (by omega) (by omega))) hb)

theorem cubeStrata_cont (a b : ℝ) (d j : ℕ) :
    Continuous (fun t => cubeStrata a b (fun i => rampCos i t) d j) := by
  induction d generalizing j with
  | zero => exact rampCos_continuous j
  | succ d ih => exact ((ih j).const_mul a).add ((ih (j+1)).const_mul b)

theorem cubeStrata_integral (a b t : ℝ) (d j : ℕ) :
    (∫ u in (0:ℝ)..1, cubeStrata a b (fun i => rampCos i (t*u)) d j) =
      cubeStrata a b (fun i => rampCos i t) d (j+1) := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    simp only [cubeStrata]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ih, ih]
    all_goals exact (((cubeStrata_cont a b d _).comp
      (continuous_const.mul continuous_id)).const_mul _).intervalIntegrable _ _

theorem box_interval {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l)
    (F : ℝ → ℝ) (hF : Continuous F) :
    (∫ x in -w..l, F (T001_112.boxFraction w l x)) =
      (l-w)*F 1 + (2*w)*(∫ u in (0:ℝ)..1, F u) := by
  have hc : Continuous (fun x => F (T001_112.boxFraction w l x)) := by
    unfold T001_112.boxFraction
    fun_prop
  have left : (∫ x in -w..0, F (T001_112.boxFraction w l x)) =
      w * ∫ u in (0:ℝ)..1, F u := by
    rw [intervalIntegral.integral_congr (g := fun x => F ((x+w)/w)) ?_,
      intervalIntegral.integral_comp_add_right (fun x => F (x/w)) w,
      intervalIntegral.integral_comp_div F hw.ne']
    · simp [hw.ne', smul_eq_mul]
    rw [uIcc_of_le (by linarith : -w ≤ 0)]
    rintro x ⟨hl,hu⟩
    simp [T001_112.boxFraction, min_eq_left (by linarith : x+w ≤ l),
      max_eq_right hu, max_eq_left (by linarith : 0 ≤ x+w)]
  have mid : (∫ x in 0..l-w, F (T001_112.boxFraction w l x)) = (l-w)*F 1 := by
    rw [intervalIntegral.integral_congr (g := fun _ => F 1) ?_, intervalIntegral.integral_const]
    · simp [smul_eq_mul]
    rw [uIcc_of_le (sub_nonneg.mpr hwl)]
    rintro x ⟨hl,hu⟩
    simp [T001_112.boxFraction, min_eq_left (by linarith : x+w ≤ l),
      max_eq_left hl, max_eq_left hw.le, hw.ne']
  have right : (∫ x in l-w..l, F (T001_112.boxFraction w l x)) =
      w * ∫ u in (0:ℝ)..1, F u := by
    rw [intervalIntegral.integral_congr (g := fun x => F ((l-x)/w)) ?_,
      intervalIntegral.integral_comp_sub_left (fun x => F (x/w)) l,
      intervalIntegral.integral_comp_div F hw.ne']
    · simp [hw.ne', smul_eq_mul]
    rw [uIcc_of_le (by linarith : l-w ≤ l)]
    rintro x ⟨hl,hu⟩
    simp [T001_112.boxFraction, min_eq_right (by linarith : l ≤ x+w),
      max_eq_left (by linarith : 0 ≤ x), max_eq_left (sub_nonneg.mpr hu)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable ..) (hc.intervalIntegrable ..),
    ← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := l-w)
      (hc.intervalIntegrable ..) (hc.intervalIntegrable ..), left, mid, right]
  ring


def activeAxis (w l : ℝ) : Measure ℝ := volume.restrict (Icc (-w) l)

private instance (w l : ℝ) : IsFiniteMeasure (activeAxis w l) :=
  inferInstanceAs (IsFiniteMeasure (volume.restrict (Icc (-w) l)))

theorem active_mass (d : ℕ) {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l) :
    (Measure.pi (fun _ : Fin d => activeAxis w l)).real univ = (l+w)^d := by
  simp [measureReal_def, Measure.pi_univ, activeAxis, Real.volume_Icc,
    ENNReal.toReal_ofReal (show 0 ≤ l + w by linarith)]

theorem cubeFraction_cont (d : ℕ) (w l : ℝ) : Continuous (cubeFraction d w l) := by
  unfold cubeFraction T001_112.boxFraction
  fun_prop

theorem active_cos (d : ℕ) {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l) (t : ℝ) :
    (∫ x, Real.cos (t * cubeFraction d w l x) ∂Measure.pi (fun _ => activeAxis w l)) =
      cubeStrata (l-w) (2*w) (fun j => rampCos j t) d 0 := by
  induction d generalizing t with
  | zero => simp [cubeFraction, cubeStrata, rampCos, measureReal_def]
  | succ d ih =>
    let μ := activeAxis w l
    let ν := Measure.pi (fun _ : Fin d => μ)
    let f := fun q : ℝ × (Fin d → ℝ) =>
      Real.cos ((t * T001_112.boxFraction w l q.1) * cubeFraction d w l q.2)
    have hi : Integrable f (μ.prod ν) := by
      apply Integrable.of_bound (C := 1)
      · have hb : Continuous (T001_112.boxFraction w l) := by unfold T001_112.boxFraction; fun_prop
        exact (Real.continuous_cos.comp (((hb.comp continuous_fst).const_mul t).mul
          ((cubeFraction_cont d w l).comp continuous_snd))).aestronglyMeasurable
      · exact .of_forall fun _ => Real.abs_cos_le_one _
    calc
      _ = ∫ q, f q ∂(μ.prod ν) := by
        rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) 0).symm).integral_comp']
        simp only [f, cubeFraction, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
          Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
          Fin.zero_succAbove, cast_eq, Fin.cons_zero, mul_assoc]
        rfl
      _ = ∫ x, cubeStrata (l-w) (2*w)
          (fun i => rampCos i (t * T001_112.boxFraction w l x)) d 0 ∂μ := by
        rw [integral_prod f hi]
        simp only [f, ν, μ, ih]
      _ = _ := by
        change (∫ x in Icc (-w) l, _) = _
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -w ≤ l)]
        have h := box_interval hw hwl (fun u =>
          cubeStrata (l-w) (2*w) (fun i => rampCos i (t*u)) d 0)
          ((cubeStrata_cont ..).comp (continuous_const.mul continuous_id))
        simpa only [mul_one, cubeStrata_integral, cubeStrata] using h

/-- All active positions are retained by integrating over `[-w,l]^d`; the
integrand in the characteristic exponent vanishes outside this rectangle. -/
theorem cube_phi_eq (d : ℕ) {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l) (κ t : ℝ) :
    T001_112.phi volume (cubeFraction d w l) κ t =
      Real.exp (2*κ*(cubeStrata (l-w) (2*w) (fun j => rampCos j t) d 0 - (l+w)^d)) := by
  classical
  let S : Set (Fin d → ℝ) := univ.pi (fun _ => Icc (-w) l)
  have he : volume.restrict S = Measure.pi (fun _ : Fin d => activeAxis w l) :=
    Measure.restrict_pi_pi (fun _ => volume) _
  have hs : ∀ x, x ∉ S → cubeFraction d w l x = 0 := by
    intro x hx
    simp only [S, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨i,hi⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (T001_112.boxFraction_support _ _ _ hi)
  have hc : Integrable (fun x => Real.cos (t*cubeFraction d w l x))
      (Measure.pi (fun _ : Fin d => activeAxis w l)) :=
    Integrable.of_bound ((Real.continuous_cos.comp ((cubeFraction_cont ..).const_mul t)).aestronglyMeasurable)
      1 (.of_forall fun _ => Real.abs_cos_le_one _)
  unfold T001_112.phi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (fun x hx => by simp [hs x hx]), he, integral_sub hc (integrable_const 1), active_cos d hw hwl,
    integral_const, smul_eq_mul, mul_one, active_mass d hw hwl]

/-- At integer harmonics all strata containing a partial coordinate vanish
in the limit. The fully captured core contributes its entire volume. -/
theorem cube_phi_harmonic_tendsto (d : ℕ) {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l) (κ : ℝ) :
    Tendsto (fun n : ℕ => T001_112.phi volume (cubeFraction d w l) κ (2*Real.pi*n)) atTop
      (𝓝 (Real.exp (-(2*κ*((l+w)^d - (l-w)^d))))) := by
  let a := l-w
  let b := 2*w
  have hc (j : ℕ) : Tendsto (fun n : ℕ => rampCos j (2*Real.pi*n)) atTop
      (𝓝 (if j=0 then (1:ℝ) else 0)) := by
    cases j with
    | zero => simp [rampCos, mul_comm (2*Real.pi), Real.cos_nat_mul_two_pi]
    | succ j =>
      simpa only [Function.comp_def, Nat.succ_ne_zero, ↓reduceIte] using (rampCos_tendsto_zero j).comp
        (Tendsto.const_mul_atTop (by positivity : 0 < 2*Real.pi) tendsto_natCast_atTop_atTop)
  have hs (m j : ℕ) : Tendsto (fun n : ℕ => cubeStrata a b
      (fun i => rampCos i (2*Real.pi*n)) m j) atTop
      (𝓝 (cubeStrata a b (fun i => if i=0 then 1 else 0) m j)) := by
    induction m generalizing j with
    | zero => exact hc j
    | succ m ih => exact ((ih j).const_mul a).add ((ih (j+1)).const_mul b)
  simp_rw [cube_phi_eq d hw hwl]
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (((hs d 0).sub (tendsto_const_nhds (x := (l+w)^d))).const_mul (2*κ))
  rw [cubeStrata_step] at h
  simpa only [a, b, Function.comp_def, sub_zero, mul_one, mul_zero, add_zero,
    show -(2*κ*((l+w)^d-(l-w)^d)) = 2*κ*((l-w)^d-(l+w)^d) by ring] using h


/-- The box law exists because all nonzero jumps come from a bounded cube. -/
theorem cube_exists_law (d : ℕ) {w l κ : ℝ} (hw : 0 < w) (hwl : w ≤ l) (hκ : 0 ≤ κ) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      charFun ν = fun t => (T001_112.phi volume (cubeFraction d w l) κ t : ℂ) := by
  obtain ⟨ν,hν,h⟩ := T001_137.exists_law (μ := Measure.pi (fun _ : Fin d => activeAxis w l))
    (cubeFraction_cont d w l).measurable hκ
  refine ⟨ν,hν,funext fun t => ?_⟩
  have hc : Integrable (fun x => Real.cos (t*cubeFraction d w l x))
      (Measure.pi (fun _ : Fin d => activeAxis w l)) :=
    Integrable.of_bound ((Real.continuous_cos.comp ((cubeFraction_cont ..).const_mul t)).aestronglyMeasurable)
      1 (.of_forall fun _ => Real.abs_cos_le_one _)
  rw [h]
  change ((T001_112.phi (Measure.pi (fun _ : Fin d => activeAxis w l)) (cubeFraction d w l) κ t : ℝ) : ℂ) = _
  rw [cube_phi_eq d hw hwl, T001_112.phi, integral_sub hc (integrable_const 1), active_cos d hw hwl,
    integral_const, smul_eq_mul, mul_one, active_mass d hw hwl]

/-- At fixed width and intensity a one-dimensional window has the same
full-turn characteristic function at every length at least its width. -/
theorem cube_phi_one {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l) (κ : ℝ) :
    T001_112.phi volume (cubeFraction 1 w l) κ (2*Real.pi) = Real.exp (-(4*κ*w)) := by
  rw [cube_phi_eq 1 hw hwl]
  change Real.exp (2*κ*((l-w)*Real.cos (2*Real.pi)+(2*w)*rampCos 1 (2*Real.pi)-(l+w)^1)) = _
  rw [rampCos_one (by positivity), Real.sin_two_pi, Real.cos_two_pi, zero_div]
  congr 1
  ring

theorem strata_homogeneous (r a b : ℝ) (v : ℕ → ℝ) (d j : ℕ) :
    cubeStrata (r*a) (r*b) v d j = r^d * cubeStrata a b v d j := by
  induction d generalizing j with
  | zero => simp [cubeStrata]
  | succ d ih => simp only [cubeStrata, ih, pow_succ]; ring

theorem strata_continuous (v : ℕ → ℝ) (d j : ℕ) :
    Continuous (fun q : ℝ × ℝ => cubeStrata q.1 q.2 v d j) := by
  induction d generalizing j with
  | zero => exact continuous_const
  | succ d ih => exact (continuous_fst.mul (ih j)).add (continuous_snd.mul (ih (j+1)))

theorem strata_core (v : ℕ → ℝ) (d j : ℕ) : cubeStrata 1 0 v d j = v j := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => simp [cubeStrata, ih]

/-- Dividing the logarithm by the volume leaves the contribution from
centres in the interior in the large-window limit. -/
theorem cube_intensive_limit (d : ℕ) {w : ℝ} (hw : 0 < w) (κ t : ℝ) :
    Tendsto (fun l : ℝ => -Real.log (T001_112.phi volume (cubeFraction d w l) κ t) / l^d)
      atTop (𝓝 (2*κ*(1-Real.cos t))) := by
  let v := fun j => rampCos j t
  have hz : Tendsto (fun l : ℝ => w/l) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul w
  have hp := ((tendsto_const_nhds (x := (1:ℝ))).sub hz).prodMk_nhds (hz.const_mul 2)
  have hs := (strata_continuous v d 0).continuousAt.tendsto.comp hp
  simp only [sub_zero, mul_zero, strata_core] at hs
  have ht := ((((tendsto_const_nhds (x := (1:ℝ))).add hz).pow d).sub hs).const_mul (2*κ)
  simp only [add_zero, one_pow, v, rampCos] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop w] with l hl
  have hpos := hw.trans_le hl
  rw [cube_phi_eq d hw hl, Real.log_exp]
  change 2*κ*((1+w/l)^d - cubeStrata (1-w/l) (2*(w/l)) v d 0) = _
  rw [show 1-w/l = l⁻¹*(l-w) by field_simp,
    show 2*(w/l) = l⁻¹*(2*w) by ring, strata_homogeneous,
    show 1+w/l = l⁻¹*(l+w) by field_simp, mul_pow, inv_pow]
  ring

theorem uniform_gap (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, 0 < j → j ≤ d → δ ≤ 1 - rampCos j (2*Real.pi) := by
  induction d with
  | zero => exact ⟨1, zero_lt_one, fun j h hj => by omega⟩
  | succ d ih =>
    obtain ⟨δ,hδ,H⟩ := ih
    have h := rampCos_lt_one d (by positivity : 0 < 2*Real.pi)
    refine ⟨min δ (1-rampCos (d+1) (2*Real.pi)), lt_min hδ (sub_pos.mpr h), ?_⟩
    intro j hj hd
    rcases Nat.eq_or_lt_of_le hd with rfl | hh
    · exact min_le_right .. 
    · exact (min_le_left ..).trans (H j hj (by omega))

/-- Uniform comparison between the full-turn exponent and the volume
of the shell, including windows whose core has zero volume. -/
theorem cube_log_bounds (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {w l κ : ℝ}, 0 < w → w ≤ l → 0 ≤ κ →
      2 * κ * δ * ((l+w)^d-(l-w)^d) ≤
        -Real.log (T001_112.phi volume (cubeFraction d w l) κ (2*Real.pi)) ∧
      -Real.log (T001_112.phi volume (cubeFraction d w l) κ (2*Real.pi)) ≤
        4 * κ * ((l+w)^d-(l-w)^d) := by
  obtain ⟨δ,hδ,H⟩ := uniform_gap d
  refine ⟨δ,hδ,fun {w l κ} hw hl hκ => ?_⟩
  let v := fun j => rampCos j (2*Real.pi)
  have h0 : v 0 = 1 := Real.cos_two_pi
  have hlower := cubeStrata_mono (sub_nonneg.mpr hl) (show 0 ≤ 2*w by positivity)
    (f := fun i => if i=0 then (1:ℝ) else -1) (g := v) d 0 (fun i _ _ => by
      split_ifs with h
      · simp [h, h0]
      · exact (abs_le.mp (abs_rampCos_le i _)).1)
  have hupper := cubeStrata_mono (sub_nonneg.mpr hl) (show 0 ≤ 2*w by positivity)
    (f := v) (g := fun i => if i=0 then (1:ℝ) else 1-δ) d 0 (fun i _ hi => by
      split_ifs with h
      · simp [h, h0]
      · have := H i (Nat.pos_of_ne_zero h) (by omega)
        dsimp [v]; linarith)
  rw [cubeStrata_step, show l-w+2*w = l+w by ring] at hlower hupper
  rw [cube_phi_eq d hw hl, Real.log_exp]
  change _ ≤ -(2*κ*(cubeStrata (l-w) (2*w) v d 0 - (l+w)^d)) ∧ _ 
  constructor
  · have := mul_le_mul_of_nonneg_left hupper hκ
    nlinarith
  · have := mul_le_mul_of_nonneg_left hlower hκ
    dsimp [v] at *
    nlinarith

/-- Two polynomial bounds express the shell volume in surface units.
The lower bound also holds when the core has zero volume. -/
theorem cube_shell_bounds (n : ℕ) {w l : ℝ} (hw : 0 < w) (hl : w ≤ l) :
    2*w*l^n ≤ (l+w)^(n+1) - (l-w)^(n+1) ∧
      (l+w)^(n+1) - (l-w)^(n+1) ≤ (2*(n+1:ℕ)*2^n : ℝ)*(w*l^n) := by
  have h0 := hw.le.trans hl
  have ha := pow_le_pow_left₀ (sub_nonneg.mpr hl) (by linarith : l-w ≤ l) n
  have hb := pow_le_pow_left₀ h0 (by linarith : l ≤ l+w) n
  constructor
  · rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_right hb (show 0 ≤ l+w by linarith)]
  · have h := abs_pow_sub_pow_le (l+w) (l-w) (n+1)
    rw [abs_of_nonneg (by linarith : 0 ≤ l+w), abs_of_nonneg (sub_nonneg.mpr hl),
      max_eq_left (by linarith), abs_of_nonneg (by linarith : 0 ≤ l+w-(l-w))] at h
    have hb' := pow_le_pow_left₀ (show 0 ≤ l+w by linarith) (by linarith : l+w ≤ 2*l) n
    rw [mul_pow] at hb'
    have h2 := (le_abs_self _).trans h
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one] at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hb' (mul_nonneg (by linarith : 0 ≤ l+w-(l-w)) (by positivity : 0 ≤ (n:ℝ)+1))]


theorem tendsto_zero_iff_of_bounds {α : Type*} {L : Filter α} {f g : α → ℝ}
    {c C : ℝ} (hc : 0 < c) (hb : ∀ᶠ x in L, 0 ≤ g x ∧ c*g x ≤ f x ∧ f x ≤ C*g x) :
    Tendsto f L (𝓝 0) ↔ Tendsto g L (𝓝 0) := by
  constructor
  · intro hf
    apply squeeze_zero' (g := fun x => f x / c) (hb.mono fun _ h => h.1)
    · exact hb.mono fun _ h => (le_div_iff₀ hc).mpr (by linarith [h.2.1])
    · simpa using hf.div_const c
  · intro hg
    apply squeeze_zero'
    · exact hb.mono fun _ h => (mul_nonneg hc.le h.1).trans h.2.1
    · exact hb.mono fun _ h => h.2.2
    · simpa using hg.const_mul C

/-- In fixed dimension n+1, assume eventually 0 < w ≤ l and κ ≥ 0. The intensity
times the partial-overlap volume tends to zero exactly when κ w lⁿ does. -/
theorem cube_shell_scaling_iff {α : Type*} {L : Filter α} (n : ℕ) {w l κ : α → ℝ}
    (h : ∀ᶠ x in L, 0 < w x ∧ w x ≤ l x ∧ 0 ≤ κ x) :
    Tendsto (fun x => κ x * ((l x+w x)^(n+1)-(l x-w x)^(n+1))) L (𝓝 0) ↔
      Tendsto (fun x => κ x*w x*l x^n) L (𝓝 0) := by
  apply tendsto_zero_iff_of_bounds (c := 2) (C := 2*(n+1:ℕ)*2^n) (by norm_num)
  filter_upwards [h] with x hx
  obtain ⟨hl,hu⟩ := cube_shell_bounds n hx.1 hx.2.1
  have hx0 := hx.1.le.trans hx.2.1
  refine ⟨mul_nonneg (mul_nonneg hx.2.2 hx.1.le) (pow_nonneg hx0 _), ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl hx.2.2]
  · nlinarith [mul_le_mul_of_nonneg_left hu hx.2.2]

theorem tendsto_negLog_iff {α : Type*} {L : Filter α} {f : α → ℝ}
    (hf : ∀ x, 0 < f x) : Tendsto (fun x => -Real.log (f x)) L (𝓝 0) ↔ Tendsto f L (𝓝 1) := by
  constructor
  · intro h
    have hh := Real.continuous_exp.continuousAt.tendsto.comp h.neg
    simpa [Function.comp_def, Real.exp_log (hf _)] using hh
  · intro h
    have hh := ((Real.continuousAt_log one_ne_zero).tendsto.comp h).neg
    simpa [Function.comp_def] using hh

/-- In fixed dimension n+1, assume eventually 0 < w ≤ l and κ ≥ 0. The full-turn
characteristic function tends to one exactly when κ w lⁿ tends to zero. -/
theorem cube_full_turn_scaling_iff {α : Type*} {L : Filter α} (n : ℕ) {w l κ : α → ℝ}
    (h : ∀ᶠ x in L, 0 < w x ∧ w x ≤ l x ∧ 0 ≤ κ x) :
    Tendsto (fun x => T001_112.phi volume (cubeFraction (n+1) (w x) (l x)) (κ x)
      (2*Real.pi)) L (𝓝 1) ↔ Tendsto (fun x => κ x*w x*l x^n) L (𝓝 0) := by
  rw [← cube_shell_scaling_iff n h, ← tendsto_negLog_iff (f := fun x => T001_112.phi volume
    (cubeFraction (n+1) (w x) (l x)) (κ x) (2*Real.pi)) (fun _ => Real.exp_pos _)]
  obtain ⟨δ,hδ,H⟩ := cube_log_bounds (n+1)
  apply tendsto_zero_iff_of_bounds (c := 2*δ) (C := 4) (by positivity)
  filter_upwards [h] with x hx
  obtain ⟨hl,hu⟩ := H hx.1 hx.2.1 hx.2.2
  have h0 := hx.1.le.trans hx.2.1
  have hs := (cube_shell_bounds n hx.1 hx.2.1).1
  have hs' : 0 ≤ (l x+w x)^(n+1)-(l x-w x)^(n+1) :=
    (mul_nonneg (by linarith [hx.1] : 0 ≤ 2*w x) (pow_nonneg h0 n)).trans hs
  exact ⟨mul_nonneg hx.2.2 hs', by linarith, by linarith⟩

/-- In dimension at least two the characteristic function at one full
turn tends to zero at positive fixed intensity and width. -/
theorem cube_full_turn_limit {n : ℕ} (hn : 0 < n) {w κ : ℝ} (hw : 0 < w) (hκ : 0 < κ) :
    Tendsto (fun l : ℝ => T001_112.phi volume (cubeFraction (n+1) w l) κ (2*Real.pi))
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,H⟩ := cube_log_bounds (n+1)
  have hpow : Tendsto (fun l : ℝ => l^n) atTop atTop := tendsto_id.atTop_pow₀ hn.ne'
  have hg := Tendsto.const_mul_atTop (by positivity : 0 < 2*κ*δ*(2*w)) hpow
  have ht : Tendsto (fun l : ℝ => -Real.log (T001_112.phi volume
      (cubeFraction (n+1) w l) κ (2*Real.pi))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hg
    filter_upwards [eventually_ge_atTop w] with l hl
    have h1 := (cube_shell_bounds n hw hl).1
    have h2 := (H hw hl hκ.le).1
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*κ*δ)]
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  simpa only [Function.comp_def, neg_neg, T001_112.phi, Real.log_exp] using he

open T001_137

section Moments
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : X → ℝ} {κ : ℝ}

/-- Integrability of the cosine offset on a possibly infinite measure. -/
theorem integrable_offset (hp : Measurable p) (hi : Integrable p μ) (t : ℝ) :
    Integrable (fun x => Real.cos (t * p x) - 1) μ := by
  refine (hi.norm.const_mul |t|).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  simpa using Real.abs_cos_sub_cos_le (t * p x) 0

theorem offset_hasDeriv (hp : Measurable p) (hi : Integrable p μ) (t : ℝ) :
    HasDerivAt (T001_112.offset μ p) (T001_112.velocity μ p t) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => Real.cos (u * p x) - 1) (F' := fun u x => -Real.sin (u * p x) * p x)
    (μ := μ) (x₀ := t) (bound := fun x => ‖p x‖) univ_mem
    (Eventually.of_forall fun u => by fun_prop)
    (integrable_offset hp hi t) (by fun_prop) ?_ hi.norm ?_).2
  · refine ae_of_all _ fun x u _ => ?_
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (u * p x)) (abs_nonneg (p x))
  · exact ae_of_all _ fun x u _ => by
      simpa using (((hasDerivAt_id' u).mul_const (p x)).cos.sub_const 1)

theorem velocity_hasDeriv (hp : Measurable p) (h2 : Integrable (fun x => p x ^ 2) μ) :
    HasDerivAt (T001_112.velocity μ p) (-(∫ x, p x ^ 2 ∂μ)) 0 := by
  have he : (∫ x, -Real.cos (0 * p x) * p x ^ 2 ∂μ) = -(∫ x, p x ^ 2 ∂μ) := by
    simp [integral_neg]
  rw [← he]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u x => -Real.sin (u * p x) * p x)
    (F' := fun u x => -Real.cos (u * p x) * p x ^ 2)
    (μ := μ) (x₀ := (0 : ℝ)) (bound := fun x => p x ^ 2) univ_mem
    (Eventually.of_forall fun u => by fun_prop) (by simp) (by fun_prop) ?_ h2 ?_).2
  · refine ae_of_all _ fun x u _ => ?_
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (p x))] using
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (u * p x)) (sq_nonneg (p x))
  · exact ae_of_all _ fun x u _ => by
      simpa [sq, mul_assoc] using ((((hasDerivAt_id' u).mul_const (p x)).sin.neg).mul_const (p x))

theorem phi_hasDeriv (hp : Measurable p) (hi : Integrable p μ) (t : ℝ) :
    HasDerivAt (T001_112.phi μ p κ)
      (T001_112.phi μ p κ t * (2 * κ * T001_112.velocity μ p t)) t :=
  ((offset_hasDeriv hp hi t).const_mul (2 * κ)).exp

theorem moments_of_line_transform (hp : Measurable p) (hi : Integrable p μ)
    (h2 : Integrable (fun x => p x ^ 2) μ) (ν : ProbabilityMeasure ℝ)
    (hm : MemLp id 2 (ν : Measure ℝ))
    (hν : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) :
    (∫ q, q ∂(ν : Measure ℝ)) = 0 ∧
      (∫ q, q ^ 2 ∂(ν : Measure ℝ)) = 2 * κ * ∫ x, p x ^ 2 ∂μ := by
  have h : HasDerivAt (T001_112.phi μ p κ) 0 0 := by
    simpa [T001_112.velocity] using phi_hasDeriv (κ := κ) hp hi 0
  have he : deriv (charFun ν) = fun t => ((deriv (T001_112.phi μ p κ) t : ℝ) : ℂ) := by
    rw [hν]
    funext t
    rw [(phi_hasDeriv (κ := κ) hp hi t).ofReal_comp.deriv, (phi_hasDeriv (κ := κ) hp hi t).deriv]
  have h' : HasDerivAt (deriv (T001_112.phi μ p κ)) (-(2 * κ * ∫ x, p x ^ 2 ∂μ)) 0 := by
    rw [show deriv (T001_112.phi μ p κ) = _ from funext fun t => (phi_hasDeriv (κ := κ) hp hi t).deriv]
    have hd := h.mul ((velocity_hasDeriv hp h2).const_mul (2 * κ))
    rw [zero_mul, zero_add, show T001_112.phi μ p κ 0 = 1 by simp [T001_112.phi], one_mul, mul_neg] at hd
    exact hd
  have h1 := iteratedDeriv_charFun_zero (μ := (ν : Measure ℝ)) (n := 1)
    (hm.mono_exponent (by norm_num))
  have hsq := iteratedDeriv_charFun_zero (μ := (ν : Measure ℝ)) (n := 2) (by simpa using hm)
  rw [iteratedDeriv_one, he] at h1
  rw [iteratedDeriv_succ, iteratedDeriv_one, he, h'.ofReal_comp.deriv] at hsq
  simp [h.deriv, Complex.I_ne_zero] at h1
  simp [Complex.I_sq] at hsq
  refine ⟨h1, Complex.ofReal_injective ?_⟩
  push_cast
  exact hsq.symm
end Moments

section Line
variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {l κ : ℝ}

/-- The charge law whose characteristic exponent uses the wrapped capture profile on one period. -/
def wrappedLaw (l κ L : ℝ) (hκ : 0 ≤ κ) : ProbabilityMeasure ℝ :=
  let μ : Measure ℝ := volume.restrict (Ioc (-(L/2)) (L/2))
  let h := T001_137.exists_law (μ := μ) (T001_137.wrapped_measurable ρ L l) hκ
  ⟨h.choose, h.choose_spec.1⟩

theorem wrappedLaw_charFun (L : ℝ) (hκ : 0 ≤ κ) :
    charFun (wrappedLaw ρ l κ L hκ) = fun t =>
      (T001_112.phi (volume.restrict (Ioc (-(L/2)) (L/2))) (T001_137.wrapped ρ L l) κ t : ℂ) :=
  (T001_137.exists_law (μ := volume.restrict (Ioc (-(L/2)) (L/2)))
    (T001_137.wrapped_measurable ρ L l) hκ).choose_spec.2

theorem wrappedLaw_charFun_tendsto (hl : 0 ≤ l) (hκ : 0 ≤ κ) (t : ℝ) :
    Tendsto (fun L => charFun (wrappedLaw ρ l κ L hκ) t) atTop
      (𝓝 (T001_112.phi volume (T001_112.captured ρ l) κ t : ℂ)) := by
  simp_rw [wrappedLaw_charFun]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (T001_137.wrapped_phi_tendsto ρ hl κ t)

/-- For a probability displacement measure, nonnegative window and nonnegative intensity,
the captured-fraction profile determines a unique charge law on the line. -/
theorem existsUnique_lineLaw (hl : 0 ≤ l) (hκ : 0 ≤ κ) :
    ∃! ν : ProbabilityMeasure ℝ, charFun ν = fun t =>
      (T001_112.phi volume (T001_112.captured ρ l) κ t : ℂ) := by
  let seq (n : ℕ) := wrappedLaw ρ l κ n hκ
  have hc : ContinuousAt (fun t => (T001_112.phi volume (T001_112.captured ρ l) κ t : ℂ)) 0 :=
    Complex.continuous_ofReal.continuousAt.comp
      (phi_hasDeriv (κ := κ) (T001_137.captured_measurable ρ l) (T001_112.captured_integral ρ hl).1 0).continuousAt
  have hseq (t : ℝ) := (wrappedLaw_charFun_tendsto ρ hl hκ t).comp tendsto_natCast_atTop_atTop
  have ht := isTightMeasureSet_of_tendsto_charFun (μ := fun n => (seq n : Measure ℝ)) hc hseq
  have hcompact : IsCompact (closure (Set.range seq)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range, Function.comp_def] using ht)
  obtain ⟨ν, _, u, hu, hconv⟩ := hcompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  have hv : charFun ν = fun t => (T001_112.phi volume (T001_112.captured ρ l) κ t : ℂ) := by
    funext t
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hconv t)
      ((hseq t).comp hu.tendsto_atTop)
  refine ⟨ν, hv, fun η hη => ?_⟩
  exact ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (μ := (η : Measure ℝ)) (ν := (ν : Measure ℝ)) (hη.trans hv.symm))

/-- The probability measure characterized by the line transform. -/
def lineLaw (hl : 0 ≤ l) (hκ : 0 ≤ κ) : ProbabilityMeasure ℝ :=
  (existsUnique_lineLaw ρ hl hκ).exists.choose

theorem lineLaw_charFun (hl : 0 ≤ l) (hκ : 0 ≤ κ) :
    charFun (lineLaw ρ hl hκ) = fun t => (T001_112.phi volume (T001_112.captured ρ l) κ t : ℂ) :=
  (existsUnique_lineLaw ρ hl hκ).exists.choose_spec

/-- Weak convergence as the real circumference tends to infinity at fixed window. -/
theorem wrappedLaw_tendsto (hl : 0 ≤ l) (hκ : 0 ≤ κ) :
    Tendsto (fun L => wrappedLaw ρ l κ L hκ) atTop (𝓝 (lineLaw ρ hl hκ)) := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs => ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t => ?_
  rw [lineLaw_charFun]
  exact (wrappedLaw_charFun_tendsto ρ hl hκ t).comp hs


theorem wrappedLaw_sq (L : ℝ) (hκ : 0 ≤ κ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 2) ∂(wrappedLaw ρ l κ L hκ : Measure ℝ) =
      ENNReal.ofReal (2 * κ * ∫ x in Ioc (-(L/2)) (L/2), (T001_137.wrapped ρ L l x) ^ 2) := by
  have hb (x : ℝ) : |T001_137.wrapped ρ L l x| ≤ 1 := by
    rw [abs_of_nonneg (show 0 ≤ T001_137.wrapped ρ L l x from measureReal_nonneg)]
    exact measureReal_le_one
  obtain ⟨hm, _, hs⟩ := T001_137.law_moments (T001_137.wrapped_measurable ρ L l)
    hb (wrappedLaw_charFun ρ L hκ (l := l))
  rw [← ofReal_integral_eq_lintegral_ofReal, hs]
  · exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hm
  · exact ae_of_all _ fun x => sq_nonneg x

/-- The line law has a finite second moment. This follows by lower semicontinuity under
weak convergence and convergence of the second moments on the circles. -/
theorem lineLaw_memLp (hl : 0 ≤ l) (hκ : 0 ≤ κ) : MemLp id 2 (lineLaw ρ hl hκ : Measure ℝ) := by
  let seq (n : ℕ) := wrappedLaw ρ l κ n hκ
  have hseq : Tendsto seq atTop (𝓝 (lineLaw ρ hl hκ)) :=
    (wrappedLaw_tendsto ρ hl hκ).comp tendsto_natCast_atTop_atTop
  have hle := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (seq n : Measure ℝ)) (μ := (lineLaw ρ hl hκ : Measure ℝ))
    (f := fun x : ℝ => x ^ 2) (by fun_prop) (fun x => sq_nonneg x)
    (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hseq hG)
  have he (n : ℕ) := wrappedLaw_sq ρ (l := l) (n : ℝ) hκ
  have hm := ENNReal.tendsto_ofReal (((T001_137.wrapped_sq_tendsto ρ hl).const_mul (2 * κ)).comp
    tendsto_natCast_atTop_atTop)
  simp only [seq, he] at hle
  simp only [Function.comp_apply] at hm
  rw [hm.liminf_eq] at hle
  rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
  refine ⟨by fun_prop, ?_⟩
  change HasFiniteIntegral (fun x : ℝ => x ^ 2) (lineLaw ρ hl hκ : Measure ℝ)
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg x)]
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- The mean vanishes, and the variance equals twice the intensity times the integrated
squared capture probability. -/
theorem lineLaw_moments (hl : 0 ≤ l) (hκ : 0 ≤ κ) :
    (∫ q, q ∂(lineLaw ρ hl hκ : Measure ℝ)) = 0 ∧
    variance id (lineLaw ρ hl hκ : Measure ℝ) = 2 * κ * ∫ x, (T001_112.captured ρ l x) ^ 2 := by
  obtain ⟨h0,hs⟩ := moments_of_line_transform (T001_137.captured_measurable ρ l)
    (T001_112.captured_integral ρ hl).1 (T001_112.captured_sq_integrable ρ hl) _
    (lineLaw_memLp ρ hl hκ) (lineLaw_charFun ρ hl hκ)
  refine ⟨h0, ?_⟩
  rw [variance_eq_sub (lineLaw_memLp ρ hl hκ)]
  simpa [id_def, h0] using hs

end Line

open T001_137 T001_128

section Periodization
variable {L : ℝ} [hL : Fact (0 < L)]

def periodIndex (L : ℝ) [h : Fact (0 < L)] : ℤ ≃ AddSubgroup.zmultiples L :=
  Equiv.ofBijective (fun k : ℤ => ⟨k • L, k, rfl⟩)
    ⟨fun _ _ he => (zsmul_left_strictMono h.out).injective (congrArg Subtype.val he),
     fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩

theorem lintegral_unfold (u : ℝ → ℝ≥0∞) :
    ∫⁻ x, u x = ∑' k : ℤ, ∫⁻ x in Ioc 0 (0 + L), u (x + k * L) := by
  rw [(isAddFundamentalDomain_Ioc (T := L) hL.out 0 volume).lintegral_eq_tsum'' u,
    ← (periodIndex L).tsum_eq]
  congr 1
  funext k
  apply lintegral_congr
  intro x
  change u ((k • L) + x) = _
  rw [zsmul_eq_mul, add_comm]

/-- Sum of the integer translates of a nonnegative extended density on one period. -/
def periodSum (L : ℝ) [Fact (0 < L)] (u : ℝ → ℝ≥0∞) (y : AddCircle L) : ℝ≥0∞ :=
  ∑' k : ℤ, u ((AddCircle.equivIoc L 0 y : ℝ) + k * L)

theorem measurable_periodSum {u : ℝ → ℝ≥0∞} (hu : AEMeasurable u) :
    AEMeasurable (periodSum L u) := by
  have pm : MeasurePreserving (fun y : AddCircle L => (AddCircle.equivIoc L 0 y : ℝ))
      volume (volume.restrict (Ioc 0 (0 + L))) :=
    (measurePreserving_subtypeVal measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc L)
  apply AEMeasurable.tsum
  intro k
  exact ((hu.comp_quasiMeasurePreserving
    (measurePreserving_add_right volume ((k : ℝ) * L)).quasiMeasurePreserving).restrict).comp_quasiMeasurePreserving pm.quasiMeasurePreserving

/-- The quotient map pushes a line density to the sum over its integer translates.
Circle volume is arc length, of total mass `L`. -/
theorem map_withDensity_periodSum {u : ℝ → ℝ≥0∞} (hu : AEMeasurable u) :
    (volume.withDensity u).map (fun x : ℝ => (x : AddCircle L)) =
      volume.withDensity (periodSum L u) := by
  ext s hs
  rw [Measure.map_apply AddCircle.measurable_mk' hs, withDensity_apply _ (hs.preimage AddCircle.measurable_mk'),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage AddCircle.measurable_mk'),
    ← lintegral_indicator hs, ← AddCircle.lintegral_preimage L 0,
    lintegral_unfold (L := L)]
  have m (k : ℤ) : AEMeasurable (fun x : ℝ => s.indicator (fun y : AddCircle L =>
      u (x + k * L)) (x : AddCircle L)) (volume.restrict (Ioc 0 (0 + L))) := by
    have := ((hu.comp_quasiMeasurePreserving
      (measurePreserving_add_right volume ((k : ℝ) * L)).quasiMeasurePreserving).indicator
        (hs.preimage AddCircle.measurable_mk')).restrict (s := Ioc 0 (0 + L))
    convert this using 1
    ext x
    by_cases h : (x : AddCircle L) ∈ s <;> simp [h]
  have shift (x : ℝ) (k : ℤ) : ((x + k * L : ℝ) : AddCircle L) = (x : AddCircle L) := by
    rw [AddCircle.coe_add]
    have : ((k * L : ℝ) : AddCircle L) = 0 := (AddCircle.coe_eq_zero_iff L).mpr ⟨k, by simp⟩
    rw [this, add_zero]
  calc
    _ = ∑' k : ℤ, ∫⁻ x in Ioc 0 (0 + L), s.indicator (fun _ => u (x + k * L)) (x : AddCircle L) := by
      congr 1
      funext k
      apply lintegral_congr
      intro x
      by_cases h : (x : AddCircle L) ∈ s <;> simp [h, shift]
    _ = _ := by
      rw [← lintegral_tsum m]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      by_cases h : (x : AddCircle L) ∈ s
      · simp [h, periodSum, AddCircle.equivIoc_coe_eq hx]
      · simp [h]

/-- The real density sums the nonnegative part of `f` over the translated representatives.
On a residue class with infinite extended sum, `toReal` assigns it zero. -/
def periodized (L : ℝ) [Fact (0 < L)] (f : ℝ → ℝ) (y : AddCircle L) : ℝ :=
  (periodSum L (fun x => ENNReal.ofReal (f x)) y).toReal

/-- For nonnegative `f`, the canonical representative gives the real `tsum` of its translates.
This equals zero wherever the series diverges. -/
theorem periodized_eq_tsum {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) (y : AddCircle L) :
    periodized L f y = ∑' k : ℤ, f ((AddCircle.equivIoc L 0 y : ℝ) + k * L) := by
  simp [periodized, periodSum, ENNReal.tsum_toReal_eq, h0]

theorem periodSum_mass {u : ℝ → ℝ≥0∞} (hu : AEMeasurable u) :
    ∫⁻ y, periodSum L u y = ∫⁻ x, u x := by
  have he := congrArg (fun μ : Measure (AddCircle L) => μ univ)
    (map_withDensity_periodSum (L := L) hu)
  simpa [Measure.map_apply AddCircle.measurable_mk', withDensity_apply] using he.symm

/-- The nonnegative series is finite almost everywhere, and its real density is integrable.
The quotient map sends the line measure with density `f` to the circle measure with this density. -/
theorem periodized_pushforward {f : ℝ → ℝ} (hf : Integrable f) (h0 : 0 ≤ᵐ[volume] f) :
    (∀ᵐ y : AddCircle L, periodSum L (fun x => ENNReal.ofReal (f x)) y < ∞) ∧
    Integrable (periodized L f) ∧ (∫ y, periodized L f y) = (∫ x, f x) ∧
    (volume.withDensity (fun x => ENNReal.ofReal (f x))).map (fun x : ℝ => (x : AddCircle L)) =
      volume.withDensity (fun y => ENNReal.ofReal (periodized L f y)) := by
  have hm := hf.aemeasurable.ennreal_ofReal
  have he := (periodSum_mass (L := L) hm).trans (ofReal_integral_eq_lintegral_ofReal hf h0).symm
  have hfin := ae_lt_top' (measurable_periodSum (L := L) hm) (he ▸ ENNReal.ofReal_ne_top)
  refine ⟨hfin, integrable_toReal_of_lintegral_ne_top (measurable_periodSum hm)
    (he ▸ ENNReal.ofReal_ne_top), ?_, ?_⟩
  · change (∫ y, (periodSum L (fun x => ENNReal.ofReal (f x)) y).toReal) = _
    rw [integral_toReal (measurable_periodSum hm) hfin, he,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae h0)]
  · rw [map_withDensity_periodSum hm]
    apply withDensity_congr_ae
    filter_upwards [hfin] with y hy
    exact (ENNReal.ofReal_toReal hy.ne).symm

/-- The closed lifted interval and the arc agree up to the single endpoint of arc length zero. -/
theorem image_Icc_ae_arc_of_le {l : ℝ} (hlL : l ≤ L) :
    ((fun x : ℝ => (x : AddCircle L)) '' Icc 0 l) =ᵐ[volume] arc L l := by
  have hn : ∀ᵐ y : AddCircle L, y ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with y hy
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : 0 < z := hz.1.lt_of_ne (by rintro rfl; simp at hy)
    exact (show (AddCircle.equivIoc L 0 (z : AddCircle L) : ℝ) ≤ l by
      rw [AddCircle.equivIoc_coe_eq (show z ∈ Ioc 0 (0 + L) from ⟨hz0, by linarith [hz.2]⟩)]
      exact hz.2)
  · intro h
    exact ⟨_, ⟨(AddCircle.equivIoc L 0 y).2.1.le, h⟩, AddCircle.coe_equivIoc⟩

/-- The two choices of arc agree almost everywhere for every real window length. -/
theorem image_Icc_ae_arc (l : ℝ) :
    ((fun x : ℝ => (x : AddCircle L)) '' Icc 0 l) =ᵐ[volume] arc L l := by
  rcases le_total l L with hl | hl
  · exact image_Icc_ae_arc_of_le hl
  have ha (y : AddCircle L) : y ∈ arc L l :=
    ((show (AddCircle.equivIoc L 0 y : ℝ) ≤ L by simpa using (AddCircle.equivIoc L 0 y).2.2)).trans hl
  exact Eventually.of_forall fun y => ⟨fun _ => ha y, fun _ =>
    ⟨_, ⟨(AddCircle.equivIoc L 0 y).2.1.le, ha y⟩, AddCircle.coe_equivIoc⟩⟩

/-- For an integrable nonnegative density on the line, wrapping a displaced closed window gives
the capture of its periodized density by the circle arc. -/
theorem wrapped_periodized_eq_arc {f : ℝ → ℝ} (hf : Integrable f) (h0 : 0 ≤ᵐ[volume] f)
    (l x : ℝ) :
    wrapped (volume.withDensity (fun z => ENNReal.ofReal (f z))) L l x =
      capture (periodized L f) (arc L l) (x : AddCircle L) := by
  let ρ := volume.withDensity (fun z => ENNReal.ofReal (f z))
  obtain ⟨_, hg, _, hd⟩ := periodized_pushforward (L := L) hf h0
  rw [wrapped_eq_capture ρ hg (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hd]
  exact setIntegral_congr_set (image_Icc_ae_arc l)

/-- Every representative gives the same real `tsum` of nonnegative translates,
including the value zero for a divergent series. -/
theorem periodized_coe_eq_tsum {f : ℝ → ℝ} (h0 : ∀ x, 0 ≤ f x) (x : ℝ) :
    periodized L f (x : AddCircle L) = ∑' k : ℤ, f (x + k * L) := by
  obtain ⟨j, hj, _⟩ := existsUnique_add_zsmul_mem_Ioc hL.out x 0
  have he : ((x + j • L : ℝ) : AddCircle L) = (x : AddCircle L) := by
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff L).mpr ⟨j, rfl⟩, add_zero]
  rw [← he, periodized_eq_tsum h0, AddCircle.equivIoc_coe_eq hj]
  refine Eq.trans ?_ ((Equiv.addRight j).tsum_eq (fun k : ℤ => f (x + k * L)))
  apply tsum_congr
  intro k
  congr 1
  change x + j • L + k * L = x + ((k + j : ℤ) : ℝ) * L
  rw [zsmul_eq_mul, Int.cast_add]
  ring

/-- A normalized nonnegative line density gives a normalized circle density, with a summable
series on almost every residue class. -/
theorem periodized_density {f : ℝ → ℝ} (hf : Integrable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∫ x, f x = 1) :
    (∀ᵐ y : AddCircle L, Summable (fun k : ℤ => f ((AddCircle.equivIoc L 0 y : ℝ) + k * L))) ∧
    Integrable (periodized L f) ∧ (∀ y, 0 ≤ periodized L f y) ∧ (∫ y, periodized L f y) = 1 := by
  obtain ⟨hfin, hi, he, _⟩ := periodized_pushforward (L := L) hf (Eventually.of_forall h0)
  refine ⟨?_, hi, fun _ => ENNReal.toReal_nonneg, he.trans h1⟩
  filter_upwards [hfin] with y hy
  exact (ENNReal.summable_toReal hy.ne).congr fun k => ENNReal.toReal_ofReal (h0 _)

end Periodization
section ClosedEndpoint
variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

/-- At positive period the closed interval of length one period covers every residue class. -/
theorem window_full {L : ℝ} (hL : 0 < L) : window L L = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc hL x 0
  refine ⟨k, ?_⟩
  simpa only [zsmul_eq_mul, zero_add] using Ioc_subset_Icc_self hk

theorem wrapped_full {L : ℝ} (hL : 0 < L) (x : ℝ) : wrapped ρ L L x = 1 := by
  simp [wrapped, window_full hL]

/-- Window folding also holds at equality. -/
theorem window_fold_le {L l : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L)
    {h : ℝ → ℝ} (hp : Function.Periodic h L) (a : ℝ) :
    ∫ s in a..a + L, (window L l).indicator (fun _ => (1 : ℝ)) s * h s =
      ∫ s in Ioc 0 l, h s := by
  rcases hlL.lt_or_eq with hlt | rfl
  · exact window_fold hl hlt hp a
  rcases hl.lt_or_eq with hpos | hz
  · simp only [window_full hpos, indicator_univ, one_mul]
    rw [hp.intervalIntegral_add_eq a 0, zero_add, intervalIntegral.integral_of_le hl]
  · subst l
    simp

/-- The folded indicator integrates to the window length throughout the closed parameter range. -/
theorem window_length_le {L l : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) (a : ℝ) :
    ∫ s in a..a + L, (window L l).indicator (fun _ => (1 : ℝ)) s = l := by
  have he := window_fold_le hl hlL (h := fun _ => 1) (fun _ => rfl) a
  simpa [Real.volume_real_Ioc_of_le hl] using he

/-- For 0 ≤ l ≤ L, the integral of the wrapped fraction over one period equals l. -/
theorem wrapped_integral_le {L l : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) (a : ℝ) :
    ∫ x in Ioc a (a + L), wrapped ρ L l x = l := by
  rcases hlL.lt_or_eq with hlt | rfl
  · exact wrapped_integral ρ hl hlt a
  rcases hl.lt_or_eq with hpos | hz
  · simp [wrapped_full ρ hpos, Real.volume_real_Ioc_of_le (show a ≤ a + l by linarith)]
  · subst l
    simp

theorem captured_zero_ae : T001_112.captured ρ 0 =ᵐ[volume] 0 := by
  obtain ⟨hi, hv⟩ := T001_112.captured_integral ρ (show (0 : ℝ) ≤ 0 by rfl)
  exact (integral_eq_zero_iff_of_nonneg (fun _ => measureReal_nonneg) hi).1 hv

/-- For 0 ≤ l ≤ L, the cross integral equals the integral of the squared wrapped fraction over one period. -/
theorem cross_integral_le {L l : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) :
    Integrable (fun x => T001_112.captured ρ l x * wrapped ρ L l x) ∧
      ∫ x, T001_112.captured ρ l x * wrapped ρ L l x =
        ∫ x in Ioc (-(L / 2)) (L / 2), wrapped ρ L l x ^ 2 := by
  rcases hlL.lt_or_eq with hlt | rfl
  · exact cross_integral ρ hl hlt
  rcases hl.lt_or_eq with hpos | hz
  · obtain ⟨hi, hv⟩ := T001_112.captured_integral ρ hl
    simp only [wrapped_full ρ hpos, mul_one, one_pow, hi, true_and, hv, setIntegral_const,
      smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (show -(l / 2) ≤ l / 2 by linarith)]
    ring
  · subst l
    have hz : (fun x => T001_112.captured ρ 0 x * wrapped ρ 0 0 x) =ᵐ[volume] 0 := by
      filter_upwards [captured_zero_ae ρ] with x hx
      simp [hx]
    exact ⟨(integrable_zero ℝ ℝ volume).congr hz.symm, by simp [integral_congr_ae hz]⟩

/-- For 0 ≤ l ≤ L, the integral of the squared wrapped fraction over one period
is at least the integral of the squared fraction on the line. -/
theorem line_sq_le_wrapped_le {L l : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) :
    ∫ x, T001_112.captured ρ l x ^ 2 ≤ ∫ x in Ioc (-(L / 2)) (L / 2), wrapped ρ L l x ^ 2 := by
  obtain ⟨hi, he⟩ := cross_integral_le ρ hl hlL
  rw [← he]
  exact integral_mono (T001_112.captured_sq_integrable ρ hl) hi fun x =>
    (sq (T001_112.captured ρ l x)).le.trans
      (mul_le_mul_of_nonneg_left (captured_le_wrapped ρ L l x) measureReal_nonneg)

/-- For 0 ≤ l ≤ L, extending the wrapped fraction by zero outside one period gives
a line integral of the absolute error equal to twice the outside mass. -/
theorem wrapped_absolute_error {L l : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) :
    ∫ x, |(Ioc (-(L / 2)) (L / 2)).indicator (wrapped ρ L l) x - T001_112.captured ρ l x| =
      2 * outside ρ L l := by
  let I := Ioc (-(L / 2)) (L / 2)
  have mI : MeasurableSet I := measurableSet_Ioc
  let p := T001_112.captured ρ l
  let q := I.indicator (wrapped ρ L l)
  have ⟨hp, hpint⟩ := T001_112.captured_integral ρ hl
  have hw := (wrapped_integrable ρ L l (-(L / 2)) (L / 2))
  have hq : Integrable q := (integrable_indicator_iff mI).mpr hw
  change (∫ x, |q x - p x|) = _
  rw [← integral_add_compl (f := fun x => |q x - p x|) mI (hq.sub hp).abs]
  have hIn : (∫ x in I, |q x - p x|) = (∫ x in I, wrapped ρ L l x) - ∫ x in I, p x := by
    rw [← integral_sub hw hp.integrableOn]
    exact setIntegral_congr_fun mI fun x hx => by
      simp only [q, indicator_of_mem hx, p, abs_of_nonneg (sub_nonneg.mpr (captured_le_wrapped ρ L l x))]
  have hOut : (∫ x in Iᶜ, |q x - p x|) = ∫ x in Iᶜ, p x :=
    setIntegral_congr_fun mI.compl fun x hx => by
      simp [q, indicator_of_notMem hx, abs_of_nonneg (show 0 ≤ p x from measureReal_nonneg)]
  have hwint := wrapped_integral_le ρ hl hlL (-(L / 2))
  rw [show -(L / 2) + L = L / 2 by ring] at hwint
  have hpi : (∫ x in I, p x) + ∫ x in Iᶜ, p x = l := (integral_add_compl mI hp).trans hpint
  rw [hIn, hOut]
  change ((∫ x in Ioc (-(L / 2)) (L / 2), wrapped ρ L l x) - _) + _ = _
  rw [hwint]
  change (l - ∫ x in I, p x) + _ = 2 * (l - ∫ x in I, p x)
  linarith

/-- Let 0 ≤ l ≤ L, and let F be measurable, vanish at zero and be C-Lipschitz on [0,1].
The error between the wrapped and line integrals of F is at most 2C times the outside mass. -/
theorem wrapped_functional_le {L l C : ℝ} (hl : 0 ≤ l) (hlL : l ≤ L) {F : ℝ → ℝ}
    (hF : Measurable F) (h0 : F 0 = 0)
    (hC : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |F u - F v| ≤ C * |u - v|) :
    |(∫ x in Ioc (-(L / 2)) (L / 2), F (wrapped ρ L l x)) - ∫ x, F (T001_112.captured ρ l x)| ≤
      2 * C * outside ρ L l := by
  let I := Ioc (-(L / 2)) (L / 2)
  let p := T001_112.captured ρ l
  let q := I.indicator (wrapped ρ L l)
  have mI : MeasurableSet I := measurableSet_Ioc
  have hp := (T001_112.captured_integral ρ hl).1
  have hq : Integrable q := (integrable_indicator_iff mI).mpr (wrapped_integrable ρ L l _ _)
  have pr (x : ℝ) : p x ∈ Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have qr (x : ℝ) : q x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ I
    · simpa only [q, indicator_of_mem hx] using
        (show wrapped ρ L l x ∈ Icc (0 : ℝ) 1 from ⟨measureReal_nonneg, measureReal_le_one⟩)
    · simp [q, hx]
  have fi {v : ℝ → ℝ} (hv : Integrable v) (hr : ∀ x, v x ∈ Icc (0 : ℝ) 1) :
      Integrable (fun x => F (v x)) := by
    refine (hv.const_mul C).mono' (hF.comp_aemeasurable hv.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simpa [h0, abs_of_nonneg (hr x).1] using hC _ (hr x) 0 (by simp)
  have hqF : (fun x => F (q x)) = I.indicator (fun x => F (wrapped ρ L l x)) := by
    funext x
    by_cases hx : x ∈ I <;> simp [q, hx, h0]
  have hqe : (∫ x, F (q x)) = ∫ x in I, F (wrapped ρ L l x) := by
    rw [hqF, integral_indicator mI]
  change |(∫ x in I, F (wrapped ρ L l x)) - ∫ x, F (p x)| ≤ _
  rw [← hqe, ← integral_sub (fi hq qr) (fi hp pr)]
  calc
    _ ≤ ∫ x, C * |q x - p x| := by
      exact norm_integral_le_of_norm_le (f := fun x => F (q x) - F (p x))
        ((hq.sub hp).abs.const_mul C) (Eventually.of_forall fun x => hC _ (qr x) _ (pr x))
    _ = 2 * C * outside ρ L l := by
      rw [integral_const_mul, wrapped_absolute_error ρ hl hlL]
      ring

/-- Summing the probabilities of closed translated full periods counts boundary atoms twice.
The excess is the mass of the endpoint lattice. -/
theorem closed_period_sum {L : ℝ} (hL : 0 < L) (a : ℝ) :
    (∑' k : ℤ, ρ (Icc (a + k • L) (a + (k + 1) • L))) =
      1 + ∑' k : ℤ, ρ {a + k • L} := by
  have split (k : ℤ) : ρ (Icc (a + k • L) (a + (k + 1) • L)) =
      ρ (Ioc (a + k • L) (a + (k + 1) • L)) + ρ {a + k • L} := by
    have hab : a + k • L ≤ a + (k + 1) • L := by
      rw [add_smul, one_smul]
      linarith
    rw [← Ioc_union_left hab, measure_union _ (measurableSet_singleton _)]
    simp
  simp_rw [split]
  rw [tsum_add, ← measure_iUnion (pairwise_disjoint_Ioc_add_zsmul a L)
    (fun _ => measurableSet_Ioc), iUnion_Ioc_add_zsmul hL a, measure_univ]

/-- For a probability displacement measure, the translated endpoint lattice is atom-free at almost every centre. -/
theorem endpoint_lattice_null_ae (L : ℝ) :
    ∀ᵐ x : ℝ, ∀ k : ℤ, ρ {-x + k • L} = 0 := by
  apply ae_all_iff.mpr
  intro k
  have he := (measurePreserving_sub_right volume (k • L)).quasiMeasurePreserving.ae
    (captured_zero_ae ρ)
  filter_upwards [he] with x hx
  rw [← measureReal_eq_zero_iff]
  simpa [T001_112.captured, neg_sub, sub_eq_neg_add] using hx

/-- Hence almost every centre gives exactly unit mass even when all lifted intervals are closed. -/
theorem closed_period_sum_ae {L : ℝ} (hL : 0 < L) :
    ∀ᵐ x : ℝ, (∑' k : ℤ, T001_112.captured ρ L (x - k • L)) = 1 := by
  filter_upwards [endpoint_lattice_null_ae ρ L] with x hx
  have ht := closed_period_sum ρ hL (-x)
  simp_rw [hx] at ht
  simp only [tsum_zero, add_zero] at ht
  have he := congrArg ENNReal.toReal ht
  rw [ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), ENNReal.toReal_one] at he
  refine Eq.trans (tsum_congr fun k : ℤ => ?_) he
  unfold T001_112.captured Measure.real
  rw [show -(x - k • L) = -x + k • L by abel,
    show L - (x - k • L) = -x + (k + 1) • L by rw [add_smul, one_smul]; abel]

/-- The extra atom is visible at the centre of a Dirac mass. -/
theorem closed_period_sum_dirac {L : ℝ} (hL : 0 < L) :
    (∑' k : ℤ, Measure.dirac (0 : ℝ) (Icc (k • L) ((k + 1) • L))) = 2 := by
  have h := closed_period_sum (Measure.dirac 0) hL 0
  simp only [zero_add] at h
  have ha : (∑' k : ℤ, Measure.dirac (0 : ℝ) {k • L}) = 1 := by
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      simp [Measure.dirac_apply', hk, hL.ne']
  rw [ha] at h
  exact h.trans (by norm_num)

end ClosedEndpoint

section HigherDerivatives
variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {l κ : ℝ}

/-- The derivatives of every positive order of the line characteristic exponent can be
taken under the integral. The same integrable captured fraction dominates all orders. -/
theorem iteratedDeriv_line_offset (hl : 0 ≤ l) (n : ℕ) :
    iteratedDeriv (n+1) (T001_112.offset volume (T001_112.captured ρ l)) =
      fun t => ∫ x, (T001_112.captured ρ l x)^(n+1) *
        iteratedDeriv (n+1) Real.cos (t * T001_112.captured ρ l x) := by
  let p := T001_112.captured ρ l
  have hp : Measurable p := captured_measurable ρ l
  have hi : Integrable p := (T001_112.captured_integral ρ hl).1
  let F (i : ℕ) (u x : ℝ) := p x ^ i * iteratedDeriv i Real.cos (u * p x)
  have hc (i : ℕ) := (Real.differentiable_iteratedDeriv_cos i).continuous
  have hmeas (i : ℕ) (u : ℝ) : Measurable (F i u) := (hp.pow_const _).mul
    ((hc i).measurable.comp (measurable_const.mul hp))
  have hb (i : ℕ) (u x : ℝ) : ‖F (i+1) u x‖ ≤ p x := by
    have h0 : 0 ≤ p x := measureReal_nonneg
    have h1 : p x ≤ 1 := measureReal_le_one
    change ‖p x ^ (i+1) * iteratedDeriv (i+1) Real.cos (u * p x)‖ ≤ p x
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
    calc
      _ ≤ p x^(i+1) * 1 := mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one _ _)
        (pow_nonneg h0 _)
      _ ≤ p x := by
        simpa [pow_succ] using mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n := i)) h0
  have hd (i : ℕ) (u x : ℝ) : HasDerivAt (fun v => F i v x) (F (i+1) u x) u := by
    have h := (Real.differentiable_iteratedDeriv_cos i (u * p x)).hasDerivAt.comp u
      ((hasDerivAt_id' u).mul_const (p x))
    convert h.const_mul (p x ^ i) using 1
    · rfl
    change p x ^ (i+1) * iteratedDeriv (i+1) Real.cos (u * p x) =
      p x ^ i * (deriv (iteratedDeriv i Real.cos) (u * p x) * (1 * p x))
    rw [iteratedDeriv_succ, pow_succ]
    ring
  induction n with
  | zero =>
    funext t
    rw [iteratedDeriv_one, (offset_hasDeriv hp hi t).deriv]
    simp only [T001_112.velocity, Nat.zero_add, iteratedDeriv_one, Real.deriv_cos, pow_one]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F (n+1)) (F' := F (n+1+1)) (μ := volume) (x₀ := t) (bound := p) univ_mem
      (Eventually.of_forall fun u => (hmeas _ u).aestronglyMeasurable)
      (hi.mono' (hmeas _ _).aestronglyMeasurable (ae_of_all _ (hb _ _)))
      (hmeas _ _).aestronglyMeasurable (ae_of_all _ fun x u _ => hb _ u x) hi
      (ae_of_all _ fun x u _ => hd _ u x)).2.deriv

/-- Odd derivatives at zero of the real log-characteristic function vanish, and its
derivative of order `2(n+1)` is `(-1)^(n+1)` times the integrated capture power times `2κ`. -/
theorem lineLaw_log_charFun_derivatives (hl : 0 ≤ l) (hκ : 0 ≤ κ) (n : ℕ) :
    let ψ := fun t : ℝ => Real.log (charFun (lineLaw ρ hl hκ) t).re
    iteratedDeriv (2*n+1) ψ 0 = 0 ∧
    iteratedDeriv (2*(n+1)) ψ 0 = (-1 : ℝ)^(n+1) *
      (2*κ * ∫ x, T001_112.captured ρ l x ^ (2*(n+1))) := by
  dsimp only
  have he : (fun t : ℝ => Real.log (charFun (lineLaw ρ hl hκ) t).re) =
      fun t => (2 * κ) * T001_112.offset volume (T001_112.captured ρ l) t := by
    funext t
    rw [lineLaw_charFun, Complex.ofReal_re, T001_112.phi, Real.log_exp]
    rfl
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  constructor
  · rw [iteratedDeriv_line_offset ρ hl, Real.iteratedDeriv_odd_cos]
    simp
  · have hh := iteratedDeriv_line_offset ρ hl (2*n+1)
    rw [show 2*n+1+1 = 2*(n+1) by omega] at hh
    rw [hh, Real.iteratedDeriv_even_cos]
    simp [integral_mul_const]
    ring
end HigherDerivatives

section HigherMoments
open scoped NNReal
def expTest (t x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t*x))

theorem expTest_measurable (t : ℝ) : Measurable (expTest t) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))

theorem compound_exp_le (r : ℝ≥0) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (t M : ℝ) (hM : 0 ≤ M) (h : ∫⁻ x, expTest t x ∂σ ≤ ENNReal.ofReal M) :
    ∫⁻ x, expTest t x ∂(compound r σ) ≤ ENNReal.ofReal (Real.exp (r*(M-1))) := by
  have hp (n : ℕ) : ∫⁻ x, expTest t x ∂(convPow σ n) ≤ (ENNReal.ofReal M)^n := by
    induction n with
    | zero => simp [convPow, expTest]
    | succ n ih =>
      rw [convPow, Measure.lintegral_conv (expTest_measurable t)]
      have hadd (x y : ℝ) : expTest t (x+y) = expTest t x * expTest t y := by
        simp [expTest, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      simp_rw [hadd, lintegral_const_mul _ (expTest_measurable t)]
      rw [lintegral_mul_const _ (expTest_measurable t), pow_succ]
      exact mul_le_mul' ih h
  have hs : HasSum (fun n : ℕ => Real.exp (-r) * ((r : ℝ)*M)^n / n.factorial)
      (Real.exp ((r : ℝ)*(M-1))) := by
    have hh : HasSum (fun n : ℕ => ((r : ℝ)*M)^n / n.factorial) (Real.exp ((r : ℝ)*M)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r : ℝ)*M)
    convert hh.mul_left (Real.exp (-r)) using 1
    · ext n; ring
    · rw [← Real.exp_add]; congr 1; ring
  rw [compound, lintegral_sum_measure, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [lintegral_smul_measure, smul_eq_mul]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-r) * r ^ n / n.factorial) * (ENNReal.ofReal M)^n :=
      mul_le_mul_right (hp n) _
    _ = _ := by
      rw [← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring

theorem exp_le_linear {t p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Real.exp (t*p) ≤ 1 + (Real.exp |t| - 1) * p := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ |t|)
    (sub_nonneg.mpr h1) h0 (show (1-p)+p = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  calc Real.exp (t*p) ≤ Real.exp (p*|t|) :=
         Real.exp_le_exp.mpr (by rw [mul_comm p]; exact mul_le_mul_of_nonneg_right (le_abs_self t) h0)
    _ ≤ _ := h.trans_eq (by ring)


theorem jump_exp_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} (hμ : μ ≠ 0) (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) (t : ℝ) :
    ∫⁻ x, expTest t x ∂(jumpLaw μ p) ≤
      ENNReal.ofReal ((μ.real univ)⁻¹ * (μ.real univ + (Real.exp |t| - 1) * ∫ x, p x ∂μ)) := by
  let C := Real.exp |t| - 1
  have hC : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))
  have hi : Integrable p μ := Integrable.of_bound hp.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  have he : ∫⁻ x, ENNReal.ofReal (1 + C*p x) ∂μ =
      ENNReal.ofReal (μ.real univ + C*∫ x, p x ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1+C*p x)
        ((integrable_const 1).add (hi.const_mul C)) (ae_of_all _ fun x => by dsimp; positivity [h0 x]),
      integral_add (integrable_const 1) (hi.const_mul _), integral_const_mul, integral_const,
      smul_eq_mul, mul_one]
  have hu : ∫⁻ x, expTest t (p x) ∂μ ≤ ENNReal.ofReal (μ.real univ + C*∫ x, p x ∂μ) := by
    rw [← he]
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (exp_le_linear (h0 x) (h1 x))
  have hu' : ∫⁻ x, expTest t (-p x) ∂μ ≤ ENNReal.ofReal (μ.real univ + C*∫ x, p x ∂μ) := by
    rw [← he]
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    simpa [C] using exp_le_linear (t := -t) (h0 x) (h1 x)
  rw [jumpLaw, lintegral_smul_measure, lintegral_add_measure,
    lintegral_map (expTest_measurable t) hp, lintegral_map (expTest_measurable t) (show Measurable (fun x => -p x) from hp.neg), smul_eq_mul]
  refine (mul_le_mul_right (add_le_add hu hu') _).trans_eq ?_
  rw [← two_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc, mul_left_comm (μ univ)⁻¹, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg), ENNReal.ofReal_inv_of_pos]
  · simp [C, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  · exact ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)


theorem finiteLaw_exp_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {p : X → ℝ} {κ : ℝ} (hμ : μ ≠ 0) (hp : Measurable p) (h0 : ∀ x, 0 ≤ p x)
    (h1 : ∀ x, p x ≤ 1) (hκ : 0 ≤ κ) (ν : ProbabilityMeasure ℝ)
    (hν : charFun ν = fun t => (T001_112.phi μ p κ t : ℂ)) (t : ℝ) :
    ∫⁻ x, expTest t x ∂(ν : Measure ℝ) ≤
      ENNReal.ofReal (Real.exp (2*κ * ((Real.exp |t| - 1) * ∫ x, p x ∂μ))) := by
  let r := Real.toNNReal (2*κ*μ.real univ)
  have hr : (r : ℝ) = 2*κ*μ.real univ := Real.coe_toNNReal _ (by positivity)
  have hpos : 0 < μ.real univ := ENNReal.toReal_pos (by simpa using hμ) (measure_ne_top _ _)
  let := T001_137.jumpLaw_prob hμ hp
  have he : (ν : Measure ℝ) = compound r (jumpLaw μ p) := by
    apply Measure.ext_of_charFun
    rw [hν]; funext z
    rw [compound_charFun, jumpLaw_charFun hp, T001_112.phi,
      integral_sub (cos_integrable hp z) (integrable_const 1), integral_const,
      smul_eq_mul, mul_one, Complex.ofReal_exp]
    congr 1
    rw [hr, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    congr 1
    field_simp
  rw [he]
  have h := compound_exp_le r (jumpLaw μ p) t _ (mul_nonneg (inv_nonneg.mpr hpos.le)
    (add_nonneg hpos.le (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (abs_nonneg _))) (integral_nonneg h0))))
    (jump_exp_le hμ hp h0 h1 t)
  convert h using 3
  rw [hr]
  field_simp
  ring

/-- All exponential moments of the infinite-line law are finite. -/
theorem lineLaw_exp_integrable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {l κ : ℝ}
    (hl : 0 ≤ l) (hκ : 0 ≤ κ) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (lineLaw ρ hl hκ : Measure ℝ) := by
  let L (n : ℕ) := (n : ℝ) + (l+1)
  have hL (n : ℕ) : l < L n := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  let seq (n : ℕ) := wrappedLaw ρ l κ (L n) hκ
  have hseq : Tendsto seq atTop (𝓝 (lineLaw ρ hl hκ)) := (wrappedLaw_tendsto ρ hl hκ).comp hn
  have hle := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μs := fun n => (seq n : Measure ℝ)) (μ := (lineLaw ρ hl hκ : Measure ℝ))
    (f := fun x : ℝ => Real.exp (t*x)) (by fun_prop) (fun x => (Real.exp_pos _).le)
    (fun _ hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hseq hG)
  have hb (n : ℕ) : ∫⁻ x, expTest t x ∂(seq n : Measure ℝ) ≤
      ENNReal.ofReal (Real.exp (2*κ*((Real.exp |t|-1)*l))) := by
    have hpos := hl.trans_lt (hL n)
    have hμ : volume.restrict (Ioc (-(L n / 2)) (L n / 2)) ≠ 0 := by
      simp [Measure.restrict_eq_zero, Real.volume_Ioc, hpos]
    have h := finiteLaw_exp_le hμ (wrapped_measurable ρ (L n) l) (fun _ => measureReal_nonneg)
      (fun _ => measureReal_le_one) hκ (seq n) (wrappedLaw_charFun ρ (L n) hκ) t
    have hlen := wrapped_integral ρ hl (hL n) (-(L n/2))
    rw [show -(L n / 2) + L n = L n / 2 by ring] at hlen
    simpa [hlen] using h
  have hf : atTop.liminf (fun n => ∫⁻ x, expTest t x ∂(seq n : Measure ℝ)) ≤
      ENNReal.ofReal (Real.exp (2*κ*((Real.exp |t|-1)*l))) := by
    apply liminf_le_of_le (by isBoundedDefault)
    intro q hq
    obtain ⟨n,hn⟩ := hq.exists
    exact hn.trans (hb n)
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos (t*x)).le)]
  exact (hle.trans hf).trans_lt ENNReal.ofReal_lt_top

/-- All finite absolute moments of the line law exist. -/
theorem lineLaw_memLp_all (ρ : Measure ℝ) [IsProbabilityMeasure ρ] {l κ : ℝ}
    (hl : 0 ≤ l) (hκ : 0 ≤ κ) (s : ℝ≥0) : MemLp id s (lineLaw ρ hl hκ : Measure ℝ) := by
  apply memLp_of_mem_interior_integrableExpSet _ s
  have he : integrableExpSet id (lineLaw ρ hl hκ : Measure ℝ) = univ :=
    Set.eq_univ_of_forall fun t => lineLaw_exp_integrable ρ hl hκ t
  simp [he]

end HigherMoments

/-- For positive side length w the product fraction is the Euclidean overlap volume
of the translated box with the window, divided by the volume w^d. -/
theorem cubeFraction_overlap (d : ℕ) {w : ℝ} (hw : 0 < w) (l : ℝ) (x : Fin d → ℝ) :
    0 < w^d ∧ cubeFraction d w l x =
      volume.real ((univ.pi fun i => Icc (x i) (x i+w)) ∩
        (univ.pi fun _ : Fin d => Icc (0:ℝ) l)) / w^d := by
  classical
  refine ⟨pow_pos hw _, ?_⟩
  have he : (univ.pi fun i => Icc (x i) (x i+w)) ∩
      (univ.pi fun _ : Fin d => Icc (0:ℝ) l) =
      univ.pi (fun i => Icc (x i) (x i+w) ∩ Icc (0:ℝ) l) := by
    ext y
    simp only [mem_inter_iff, mem_univ_pi]
    constructor
    · exact fun ⟨h,g⟩ i => ⟨h i,g i⟩
    · exact fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩
  rw [he, cubeFraction, measureReal_def]
  change _ = (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) _).toReal / _
  rw [Measure.pi_pi, ENNReal.toReal_prod]
  simp only [T001_112.boxFraction_overlap, measureReal_def, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- For 0 < w ≤ l, the exact lattice mass of the cube law is the exponential of
minus twice the intensity times the volume occupied by partial overlaps. -/
theorem cube_integer_mass (d : ℕ) {w l κ : ℝ} (hw : 0 < w) (hwl : w ≤ l)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h : charFun ν = fun t => (T001_112.phi volume (cubeFraction d w l) κ t : ℂ)) :
    ν.real (range ((↑) : ℤ → ℝ)) = Real.exp (-(2*κ*((l+w)^d-(l-w)^d))) := by
  apply integer_mass_of_harmonics
  rw [h]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (cube_phi_harmonic_tendsto d hw hwl κ)


/-- For each possible number of ramp coordinates the binomial coefficient counts their
choices among the axes. -/
theorem cubeStrata_binomial (a b : ℝ) (v : ℕ → ℝ) (d j : ℕ) :
    cubeStrata a b v d j = ∑ k ∈ Finset.range (d+1),
      (d.choose k : ℝ) * a ^ (d-k) * b ^ k * v (j+k) := by
  let c (n j k : ℕ) := (n.choose k : ℝ) * a ^ (n-k) * b ^ k * v (j+k)
  change cubeStrata a b v d j = ∑ k ∈ Finset.range (d+1), c d j k
  have hfirst (n j : ℕ) : c (n+1) j 0 = a * c n j 0 := by simp [c, pow_succ]; ring
  have hlast (n j : ℕ) : c n j (n+1) = 0 := by simp [c]
  have hmiddle (n j i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      c (n+1) j (i+1) = b * c n (j+1) i + a * c n j (i+1) := by
    have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain hlt | rfl := lt_or_eq_of_le hle
    · simp only [c, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
      rw [show n-i = n-(i+1)+1 by omega, pow_succ a, pow_succ b,
        show j + 1 + i = j + (i+1) by omega]
      ring
    · simp [c, pow_succ, Nat.add_comm, Nat.add_left_comm]
      ring
  induction d generalizing j with
  | zero => simp [cubeStrata, c]
  | succ n ih =>
    rw [cubeStrata, ih, ih]
    symm
    calc
      ∑ k ∈ Finset.range (n+1+1), c (n+1) j k =
          (∑ i ∈ Finset.range (n+1), c (n+1) j (i+1)) + c (n+1) j 0 :=
        Finset.sum_range_succ' _ _
      _ = b * (∑ i ∈ Finset.range (n+1), c n (j+1) i) +
          a * (∑ i ∈ Finset.range (n+1), c n j (i+1)) + a * c n j 0 := by
        rw [Finset.sum_congr rfl (hmiddle n j), Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hfirst]
      _ = b * (∑ i ∈ Finset.range (n+1), c n (j+1) i) +
          a * (∑ k ∈ Finset.range (n+1+1), c n j k) := by
        rw [Finset.sum_range_succ' (c n j), mul_add]; ring
      _ = _ := by rw [Finset.sum_range_succ (c n j), hlast, add_zero, add_comm]

/-- At one full turn, the coefficients count the positions with each number of ramp axes. -/
theorem cube_phi_two_pi_binomial (d : ℕ) {w l : ℝ} (hw : 0 < w) (hwl : w ≤ l) (κ : ℝ) :
    T001_112.phi volume (cubeFraction d w l) κ (2*Real.pi) = Real.exp (2*κ*
      ((∑ k ∈ Finset.range (d+1), (d.choose k : ℝ) * (l-w)^(d-k) * (2*w)^k *
        rampCos k (2*Real.pi)) - (l+w)^d)) := by
  simp only [cube_phi_eq d hw hwl, cubeStrata_binomial, Nat.zero_add]


/-- In dimension one the probability of integer charge is independent
of the window length once the window contains one complete profile. -/
theorem interval_integer_mass {w l κ : ℝ} (hw : 0 < w) (hl : w ≤ l)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : charFun ν = fun t => (T001_112.phi volume (cubeFraction 1 w l) κ t : ℂ)) :
    ν.real (range ((↑) : ℤ → ℝ)) = Real.exp (-(4*κ*w)) := by
  rw [cube_integer_mass 1 hw hl hν]
  congr 1
  ring

/-- In fixed dimension n+1, assume eventually 0 < w ≤ l, κ ≥ 0, and a probability law
with the cube characteristic function. Its integer probability tends to one exactly when κ w lⁿ tends to zero. -/
theorem cube_integer_mass_scaling_iff {α : Type*} {L : Filter α} (n : ℕ) {w l κ : α → ℝ}
    (ν : α → Measure ℝ) [∀ x, IsProbabilityMeasure (ν x)]
    (h : ∀ᶠ x in L, 0 < w x ∧ w x ≤ l x ∧ 0 ≤ κ x)
    (hν : ∀ᶠ x in L, charFun (ν x) = fun t =>
      (T001_112.phi volume (cubeFraction (n+1) (w x) (l x)) (κ x) t : ℂ)) :
    Tendsto (fun x => (ν x).real (range ((↑) : ℤ → ℝ))) L (𝓝 1) ↔
      Tendsto (fun x => κ x*w x*l x^n) L (𝓝 0) := by
  let r := fun x => κ x*((l x+w x)^(n+1)-(l x-w x)^(n+1))
  have he : (fun x => (ν x).real (range ((↑) : ℤ → ℝ))) =ᶠ[L] (fun x => Real.exp (-(2*r x))) := by
    filter_upwards [h,hν] with x hx hνx
    rw [cube_integer_mass (n+1) hx.1 hx.2.1 hνx]
    dsimp [r]
    congr 1
    ring
  rw [tendsto_congr' he, ← cube_shell_scaling_iff n h,
    ← tendsto_negLog_iff (f := fun x => Real.exp (-(2*r x))) (fun _ => Real.exp_pos _)]
  simp only [Real.log_exp, neg_neg]
  constructor
  · intro ht
    have h' := ht.const_mul (1/2 : ℝ)
    simpa only [← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),
      one_mul, mul_zero] using h'
  · intro ht
    simpa [r] using ht.const_mul 2

/-- In dimension at least two the probability of integer charge vanishes
as the side length grows at fixed positive width and intensity. -/
theorem cube_integer_mass_limit {n : ℕ} (hn : 0 < n) {w κ : ℝ} (hw : 0 < w) (hκ : 0 < κ)
    (ν : ℝ → Measure ℝ) [∀ l, IsProbabilityMeasure (ν l)]
    (hν : ∀ᶠ l : ℝ in atTop, charFun (ν l) = fun t =>
      (T001_112.phi volume (cubeFraction (n+1) w l) κ t : ℂ)) :
    Tendsto (fun l => (ν l).real (range ((↑) : ℤ → ℝ))) atTop (𝓝 0) := by
  have ht : Tendsto (fun l : ℝ => 2*κ*((l+w)^(n+1)-(l-w)^(n+1))) atTop atTop := by
    have hg := Tendsto.const_mul_atTop (by positivity : 0 < 2*κ*(2*w))
      (tendsto_id.atTop_pow₀ (n := n) hn.ne' : Tendsto (fun l : ℝ => l^n) atTop atTop)
    refine tendsto_atTop_mono' _ ?_ hg
    filter_upwards [eventually_ge_atTop w] with l hl
    have := mul_le_mul_of_nonneg_left (cube_shell_bounds n hw hl).1 (by positivity : 0 ≤ 2*κ)
    simpa only [id_eq, mul_assoc] using this
  apply (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).congr'
  filter_upwards [eventually_ge_atTop w,hν] with l hl hνl
  exact (cube_integer_mass (n+1) hw hl hνl).symm



def cube_exists_law_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#LIMIT-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_exists_law"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 606
    lineEnd := 606
    latexLabel := none
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def cubeFraction_overlap_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cubeFraction_overlap" }

def cube_phi_two_pi_binomial_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_phi_two_pi_binomial" }

def cube_integer_mass_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_integer_mass" }

def interval_integer_mass_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.interval_integer_mass" }

def cube_full_turn_scaling_iff_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_full_turn_scaling_iff" }

def cube_integer_mass_scaling_iff_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_integer_mass_scaling_iff" }

def unrestricted_law_iff_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.unrestricted_law_iff" }

def law_memLp_iff_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.law_memLp_iff" }

def integer_mass_of_harmonics_provenance : ProvenanceRecord :=
  { cube_exists_law_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.integer_mass_of_harmonics" }

def cube_intensive_limit_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#LIMIT-03"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_intensive_limit"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 1961
    lineEnd := 1961
    latexLabel := none
  }
  signedBy := ⟨"arossia94", "gpt-6.2-astra", .ultra⟩

def lineLaw_exp_integrable_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.lineLaw_exp_integrable" }

def lineLaw_memLp_all_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.lineLaw_memLp_all" }

def lineLaw_log_charFun_derivatives_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.lineLaw_log_charFun_derivatives" }

def closed_period_sum_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.closed_period_sum" }

def closed_period_sum_ae_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.closed_period_sum_ae" }

def closed_period_sum_dirac_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.closed_period_sum_dirac" }

def cube_full_turn_limit_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_full_turn_limit" }

def cube_integer_mass_limit_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cube_integer_mass_limit" }

def existsUnique_lineLaw_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.existsUnique_lineLaw" }

def lineLaw_charFun_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.lineLaw_charFun" }

def lineLaw_memLp_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.lineLaw_memLp" }

def lineLaw_moments_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.lineLaw_moments" }

def wrappedLaw_tendsto_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.wrappedLaw_tendsto" }

def periodized_density_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.periodized_density" }

def periodized_pushforward_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.periodized_pushforward" }

def periodized_coe_eq_tsum_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.periodized_coe_eq_tsum" }

def wrapped_periodized_eq_arc_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.wrapped_periodized_eq_arc" }

def wrapped_integral_le_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.wrapped_integral_le" }

def cross_integral_le_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.cross_integral_le" }

def wrapped_functional_le_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.wrapped_functional_le" }

def line_sq_le_wrapped_le_provenance : ProvenanceRecord :=
  { cube_intensive_limit_provenance with leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_145.line_sq_le_wrapped_le" }

end LeanHEP.Topics.StrongCP.Extensions.T001_145
