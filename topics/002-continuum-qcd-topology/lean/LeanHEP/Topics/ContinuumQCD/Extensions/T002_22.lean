/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.ContinuumQCD.Defs.Upstream
import LeanHEP.Topics.ContinuumQCD.Extensions.T002_10
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Data.Nat.Choose.Sum

/-!
# Real zeros of the tilt of a sum of independent charges

Let `S` be the sum of `n` copies of a real charge under the product probability
law. In the normalization of T002-10 the absolute-moment radius is
`1 / (E|S| + 1)`. For a bounded measurable charge with nonzero mean, `E|S|`
is of order `n`. For a bounded measurable centered charge with positive second moment,
it is of order `√n`. The latter estimate follows from the second and fourth moments of
the sum. An almost surely zero charge has constant unit tilt.

The tilt factors at every real parameter. For positive `n` its real zero set
and its distance to the nearest real zero are independent of `n`, including
the case of an empty zero set. For each `n ≥ 1` the distances are `π/2` for `n`
independent fair signs and `π/(2n)` for the single fair sign of amplitude `n`
in T002-10.

The product law is an assumption of this abstract model. The link to the
pinned regulator is its T002-10 moment formula under the explicit unit-rate
hypothesis in `unit_rate_radius`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LeanHEP.Topics.ContinuumQCD.Extensions.T002_22


variable {α : Type*} [MeasurableSpace α]

/-- Normalized real-parameter tilt for unit weight on a probability space. -/
noncomputable def tilt (μ : Measure α) (q : α → ℝ) (t : ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * (t : ℂ) * (q x : ℂ)) ∂μ

def totalCharge (n : ℕ) (q : α → ℝ) (x : Fin n → α) : ℝ := ∑ i, q (x i)

/-- The tilt of the sum factors under the product law, including the empty product. -/
theorem product_tilt (μ : Measure α) [IsProbabilityMeasure μ] (q : α → ℝ) (n : ℕ) (t : ℝ) :
    tilt (Measure.pi (fun _ : Fin n => μ)) (totalCharge n q) t = tilt μ q t ^ n := by
  unfold tilt totalCharge
  simp_rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simpa using (integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ)
    (fun x => Complex.exp (Complex.I * (t : ℂ) * (q x : ℂ))))

/-- Extended distance to the nearest real zero. The infimum of the empty set is infinity. -/
noncomputable def zeroDistance (F : ℝ → ℂ) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ // F t = 0}, edist (t : ℝ) 0

/-- For at least one factor, every real zero is inherited from the single-site law. -/
theorem product_zero_set (μ : Measure α) [IsProbabilityMeasure μ] (q : α → ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    {t | tilt (Measure.pi (fun _ : Fin n => μ)) (totalCharge n q) t = 0} =
      {t | tilt μ q t = 0} := by
  ext t
  simp [product_tilt, hn]

theorem product_zeroDistance (μ : Measure α) [IsProbabilityMeasure μ] (q : α → ℝ)
    {n : ℕ} (hn : n ≠ 0) :
    zeroDistance (tilt (Measure.pi (fun _ : Fin n => μ)) (totalCharge n q)) =
      zeroDistance (tilt μ q) := by
  change (⨅ t : {t // t ∈ {s | tilt (Measure.pi (fun _ : Fin n => μ)) (totalCharge n q) s = 0}},
    edist (t : ℝ) 0) = _
  rw [product_zero_set μ q hn]
  rfl

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {q : α → ℝ}

/-- The first absolute moment controls the deviation of the normalized tilt from one. -/
theorem norm_tilt_sub_one_le (hq : Integrable q μ) (t : ℝ) :
    ‖tilt μ q t - 1‖ ≤ |t| * ∫ x, |q x| ∂μ := by
  let phase (a : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * (a : ℂ))
  have hphase (a : ℝ) : phase a = Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) := by
    unfold phase
    rw [Complex.ofReal_mul]
    congr 1
    ring
  have hint : Integrable (fun x => phase (q x)) μ := by
    apply Integrable.of_bound ((show Continuous phase by unfold phase; fun_prop).comp_aestronglyMeasurable
      hq.aestronglyMeasurable) 1
    exact ae_of_all _ fun x => le_of_eq (by rw [hphase, Complex.norm_exp_ofReal_mul_I])
  have hdiff (x : α) : ‖phase (q x) - 1‖ ≤ |t| * |q x| := by
    have h := T002_10.norm_exp_I_mul_sub_le (t * q x) 0
    simpa [hphase, mul_comm Complex.I, abs_mul] using h
  change ‖(∫ x, phase (q x) ∂μ) - 1‖ ≤ _
  rw [← show (∫ _ : α, (1 : ℂ) ∂μ) = 1 by simp, ← integral_sub hint (integrable_const _)]
  calc
    _ ≤ ∫ x, ‖phase (q x) - 1‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, |t| * |q x| ∂μ :=
      integral_mono (hint.sub (integrable_const _)).norm (hq.abs.const_mul _) hdiff
    _ = _ := integral_const_mul ..

/-- The probability-law specialization of the absolute-moment criterion of T002-10.
The multiplicative form also covers a vanishing moment. -/
theorem tilt_ne_zero_of_moment (hq : Integrable q μ) {t : ℝ}
    (ht : |t| * (∫ x, |q x| ∂μ) < 1) : tilt μ q t ≠ 0 := by
  intro h
  have hle := norm_tilt_sub_one_le hq t
  rw [h] at hle
  simpa using hle.trans_lt ht

/-- The explicit radius of T002-10 for a product law with unit weight. -/
theorem product_radius (hq : Integrable q μ) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let A := ∫ x, |totalCharge n q x| ∂ν
    0 < 1 / (A + 1) ∧ ∀ t : ℝ, |t| < 1 / (A + 1) → tilt ν (totalCharge n q) t ≠ 0 := by
  intro ν A
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hpos : 0 < A + 1 := by linarith
  refine ⟨one_div_pos.mpr hpos, fun t ht => ?_⟩
  have hs : Integrable (totalCharge n q) ν :=
    integrable_finsetSum _ fun i _ => integrable_comp_eval (i := i) hq
  apply tilt_ne_zero_of_moment hs
  exact (mul_le_mul_of_nonneg_left (show A ≤ A + 1 by linarith) (abs_nonneg t)).trans_lt
    ((lt_div_iff₀ hpos).mp ht)

end

/-- Under a unit gauge rate the normalization and weighted moment in T002-10
reduce to those of a probability law. -/
theorem unit_rate_radius {s : YM.Lattice.Side} {F : ℕ} (R : YM.Massive.Regulator s F)
    (Q : C(YM.QCD.Lat.Grid s, ℝ)) (h : ∀ U, R.gaugeRate U = 1) :
    ‖R.Z‖ / (T002_10.chargeMomentAbs R Q + 1) =
      1 / ((∫ U, |Q U| ∂YM.Wilson.prior YM.QCD.su s) + 1) := by
  simp [R.partition, T002_10.chargeMomentAbs, h]

theorem empty_product_zeroDistance {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (q : α → ℝ) :
    zeroDistance (tilt (Measure.pi (fun _ : Fin 0 => μ)) (totalCharge 0 q)) = ⊤ := by
  simp [zeroDistance, product_tilt]

/-- Law of the independent copies on the finite product. -/
abbrev productLaw (μ : Measure α) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ μ)

omit [MeasurableSpace α] in
lemma sumAbsBound {f : α → ℝ} {M : ℝ} (hb : ∀ x, |f x| ≤ M) (n : ℕ)
    (x : Fin n → α) : |totalCharge n f x| ≤ n * M := by
  calc
    _ ≤ ∑ i, |f (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, M := Finset.sum_le_sum fun i _ ↦ hb (x i)
    _ = _ := by simp

lemma boundedPowerIntegrable {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (k : ℕ) :
    Integrable (fun x ↦ f x ^ k) μ := by
  refine Integrable.of_bound ((hf.pow_const k).aestronglyMeasurable) (M ^ k)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb x) _

lemma iidSumMeasurable {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (totalCharge n f) := by
  unfold totalCharge
  fun_prop

/-- The triangle inequality and the mean give opposite bounds on the absolute moment. -/
theorem iidLinearMomentBounds {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Integrable f μ) (n : ℕ) :
    n * |∫ x, f x ∂μ| ≤ ∫ x, |totalCharge n f x| ∂(productLaw μ n) ∧
      (∫ x, |totalCharge n f x| ∂(productLaw μ n)) ≤ n * ∫ x, |f x| ∂μ := by
  have he (g : α → ℝ) (hg : Integrable g μ) :
      (∫ x, totalCharge n g x ∂(productLaw μ n)) = n * ∫ y, g y ∂μ := by
    unfold totalCharge
    rw [integral_finsetSum _ (fun i _ ↦ integrable_comp_eval hg)]
    have hc (i : Fin n) := integral_comp_eval (μ := fun _ : Fin n ↦ μ) (i := i) hg.aestronglyMeasurable
    simp [hc]
  have hi (g : α → ℝ) (hg : Integrable g μ) :
      Integrable (totalCharge n g) (productLaw μ n) :=
    integrable_finsetSum _ fun i _ ↦ integrable_comp_eval hg
  constructor
  · have h := abs_integral_le_integral_abs (μ := productLaw μ n) (f := totalCharge n f)
    simpa [he f hf, abs_mul] using h
  · rw [← he _ hf.abs]
    exact integral_mono (hi f hf).abs (hi _ hf.abs) fun x ↦ Finset.abs_sum_le_sum_abs _ _

def sumPowerIntegral (μ : Measure α) (f : α → ℝ) (n k : ℕ) : ℝ :=
  ∫ x, totalCharge n f x ^ k ∂(productLaw μ n)

lemma sumPowerIntegral_succ {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (n k : ℕ) :
    sumPowerIntegral μ f (n + 1) k =
      ∑ j ∈ Finset.range (k + 1),
        (∫ x, f x ^ j ∂μ) * sumPowerIntegral μ f n (k - j) * (k.choose j : ℝ) := by
  let ν := productLaw μ n
  let S := totalCharge n f
  have hj (j : ℕ) : Integrable (fun p : α × (Fin n → α) ↦
      f p.1 ^ j * S p.2 ^ (k - j) * (k.choose j : ℝ)) (μ.prod ν) :=
    ((boundedPowerIntegrable hf hb j).mul_prod
      (boundedPowerIntegrable (iidSumMeasurable hf n) (sumAbsBound hb n) (k-j))).mul_const _
  calc
    _ = ∫ p : α × (Fin n → α), (f p.1 + S p.2) ^ k ∂(μ.prod ν) := by
      unfold sumPowerIntegral
      rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).symm).integral_comp']
      simp only [totalCharge, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.sum_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
        Fin.zero_succAbove, cast_eq, Fin.cons_zero, S, ν]
    _ = _ := by
      simp_rw [add_pow]
      rw [integral_finsetSum _ fun j _ ↦ hj j]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_mul_const, integral_prod_mul (fun x ↦ f x ^ j) (fun x ↦ S x ^ (k-j))]
      rfl

lemma centeredPowerIntegrals {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (hmean : ∫ x, f x ∂μ = 0)
    (n : ℕ) :
    sumPowerIntegral μ f n 1 = 0 ∧
    sumPowerIntegral μ f n 2 = n * (∫ x, f x ^ 2 ∂μ) ∧
    sumPowerIntegral μ f n 4 = n * (∫ x, f x ^ 4 ∂μ) +
      3 * n * (n - 1 : ℝ) * (∫ x, f x ^ 2 ∂μ) ^ 2 := by
  have hz (m : ℕ) : sumPowerIntegral μ f m 0 = 1 := by simp [sumPowerIntegral]
  induction n with
  | zero => simp [sumPowerIntegral, totalCharge]
  | succ n ih =>
    obtain ⟨h₁, h₂, h₄⟩ := ih
    have H := sumPowerIntegral_succ (μ := μ) hf hb n
    refine ⟨?_, ?_, ?_⟩
    · simpa [Finset.sum_range_succ, hmean, h₁, hz] using H 1
    · rw [H 2]
      norm_num [Finset.sum_range_succ, Nat.choose, hmean, h₂, hz]
      ring
    · rw [H 4]
      norm_num [Finset.sum_range_succ, Nat.choose, hmean, h₁, h₂, h₄, hz]
      ring

theorem absMoment_pointwise (t x : ℝ) (ht : 0 ≤ t) :
    t ^ 2 * x ^ 2 ≤ t ^ 3 * |x| + x ^ 4 := by
  have ha := abs_nonneg x
  by_cases h : |x| ≤ t
  · have hh := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg t) ha)
    nlinarith [sq_abs x, sq_nonneg (x ^ 2),
      show t ^ 2 * |x| ^ 2 = t ^ 2 * x ^ 2 by rw [sq_abs]]
  · have hh := pow_le_pow_left₀ ht (le_of_not_ge h) 2
    rw [sq_abs] at hh
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg x),
      mul_nonneg (pow_nonneg ht 3) ha]

/-- Absolute first moment bounds with constants depending only on the normalized
second moment and the fourth-moment bound. -/
theorem absMoment_sqrt_bounds {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {n : ℕ} (hn : 1 ≤ n) {v B : ℝ}
    (hv : 0 < v) (hB : 0 ≤ B)
    (h₁ : Integrable (fun x => |g x|) μ)
    (h₂ : Integrable (fun x => g x ^ 2) μ)
    (h₄ : Integrable (fun x => g x ^ 4) μ)
    (hm₂ : ∫ x, g x ^ 2 ∂μ = n * v)
    (hm₄ : ∫ x, g x ^ 4 ∂μ ≤ (n : ℝ) ^ 2 * B) :
    v / (2 * (1 + 2 * B / v)) * Real.sqrt n ≤ ∫ x, |g x| ∂μ ∧
    (∫ x, |g x| ∂μ) ≤ (1 + v) * Real.sqrt n := by
  let s := Real.sqrt (n : ℝ)
  let d := 1 + 2 * B / v
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < s := Real.sqrt_pos.2 hnr
  have hs₂ : s ^ 2 = (n : ℝ) := Real.sq_sqrt hnr.le
  have hd₁ : 1 ≤ d := by exact le_add_of_nonneg_right (by positivity)
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one hd₁
  have hdv : 2 * B ≤ d ^ 2 * v := by
    have he : d * v = v + 2 * B := by dsimp [d]; field_simp
    nlinarith [mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr hd₁)) hv.le]
  constructor
  · have hm := integral_mono (h₂.const_mul ((d*s)^2))
        ((h₁.const_mul ((d*s)^3)).add h₄)
        (fun x => absMoment_pointwise (d*s) (g x) (mul_nonneg hd.le hs.le))
    change (∫ x, (d*s)^2 * g x ^ 2 ∂μ) ≤
      ∫ x, (d*s)^3 * |g x| + g x ^ 4 ∂μ at hm
    rw [integral_add (h₁.const_mul _) h₄, integral_const_mul, integral_const_mul, hm₂] at hm
    have htail : (n : ℝ)^2 * B ≤ (d*s)^2 * (n*v) / 2 := by
      rw [← hs₂]
      nlinarith [mul_le_mul_of_nonneg_left hdv (show 0 ≤ s ^ 4 by positivity)]
    apply le_of_mul_le_mul_left (a := (d*s)^3) _ (by positivity)
    calc
      (d*s)^3 * (v / (2 * d) * s) = (d*s)^2 * (n*v) / 2 := by
        rw [← hs₂]
        field_simp
      _ ≤ (d*s)^3 * (∫ x, |g x| ∂μ) := by linarith
  · have hm := integral_mono (h₁.const_mul s) ((integrable_const (s^2)).add h₂)
        (fun x => show s * |g x| ≤ s^2 + g x ^ 2 by
          nlinarith [sq_nonneg (s - |g x|), sq_abs (g x), mul_nonneg hs.le (abs_nonneg (g x))])
    change (∫ x, s * |g x| ∂μ) ≤ ∫ x, s^2 + g x ^ 2 ∂μ at hm
    rw [integral_add (integrable_const _) h₂, integral_const_mul, hm₂] at hm
    simp only [integral_const, probReal_univ, one_smul] at hm
    apply le_of_mul_le_mul_left (a := s) _ hs
    change s * _ ≤ s * ((1+v)*s)
    nlinarith [show s^2 * v = n * v by rw [hs₂]]

/-- Two-sided square-root bounds on the absolute first moment of a sum of independent
copies of a bounded measurable centered charge of positive second moment. The constants
depend only on the one-factor law. -/
theorem iidCenteredMomentBounds {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf : Measurable f) {M : ℝ} (hb : ∀ x, |f x| ≤ M) (hmean : ∫ x, f x ∂μ = 0)
    (hv : 0 < ∫ x, f x ^ 2 ∂μ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      c * Real.sqrt n ≤ ∫ x, |totalCharge n f x| ∂(productLaw μ n) ∧
      (∫ x, |totalCharge n f x| ∂(productLaw μ n)) ≤ C * Real.sqrt n := by
  let v := ∫ x, f x ^ 2 ∂μ
  let w := ∫ x, f x ^ 4 ∂μ
  let B := w + 3 * v ^ 2
  have hv' : 0 < v := hv
  have hw : 0 ≤ w := integral_nonneg fun x ↦ by positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨v / (2 * (1 + 2 * B / v)), by positivity, 1 + v, by positivity, ?_⟩
  intro n hn
  have hint (k : ℕ) := boundedPowerIntegrable (μ := productLaw μ n)
    (iidSumMeasurable hf n) (sumAbsBound hb n) k
  obtain ⟨_, h₂, h₄⟩ := centeredPowerIntegrals hf hb hmean n
  apply absMoment_sqrt_bounds hn hv' hB (g := totalCharge n f)
    (by simpa using (hint 1).abs) (hint 2) (hint 4) h₂
  change sumPowerIntegral μ f n 4 ≤ n ^ 2 * B
  rw [h₄]
  change n * w + 3 * n * (n - 1 : ℝ) * v ^ 2 ≤ (n : ℝ) ^ 2 * (w + 3 * v ^ 2)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hn') (by positivity : 0 ≤ (n : ℝ))) hw,
    mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (sq_nonneg v)]

/-- The guaranteed radius shrinks on the inverse-square-root scale for a
bounded measurable centered charge of positive second moment. -/
theorem centered_radius_bounds {μ : Measure α} [IsProbabilityMeasure μ] {q : α → ℝ}
    (hq : Measurable q) {M : ℝ} (hb : ∀ x, |q x| ≤ M) (hm : ∫ x, q x ∂μ = 0)
    (hv : 0 < ∫ x, q x ^ 2 ∂μ) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      let A := ∫ x, |totalCharge n q x| ∂(productLaw μ n)
      1 / (C * Real.sqrt n + 1) ≤ 1 / (A + 1) ∧
        1 / (A + 1) ≤ 1 / (c * Real.sqrt n + 1) := by
  obtain ⟨c, hc, C, hC, h⟩ := iidCenteredMomentBounds hq hb hm hv
  refine ⟨c, hc, C, hC, fun n hn => ?_⟩
  intro A
  obtain ⟨hl, hu⟩ := h n hn
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  exact ⟨one_div_le_one_div_of_le (by linarith) (add_le_add_left hu 1),
    one_div_le_one_div_of_le (by positivity) (add_le_add_left hl 1)⟩

/-- The fair two-point law used in T002-10. -/
noncomputable def fairSignLaw : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- A single sign with amplitude `a`. -/
def signCharge (a : ℝ) (b : Bool) : ℝ := if b then a else -a

instance fairSignLaw_isProbabilityMeasure : IsProbabilityMeasure fairSignLaw :=
  T002_10.abstract_positive_weight_zeros_and_shrinking_radius.1

theorem fairSign_tilt (a t : ℝ) :
    tilt fairSignLaw (signCharge a) t = (Real.cos (a * t) : ℂ) :=
  T002_10.abstract_positive_weight_zeros_and_shrinking_radius.2.1 a t

/-- With independent signs the one-sign characteristic function is raised to the
number of sites. This also covers the empty product. -/
theorem independent_sign_tilt (n : ℕ) (t : ℝ) :
    tilt (Measure.pi (fun _ : Fin n => fairSignLaw)) (totalCharge n (signCharge 1)) t =
      (Real.cos t : ℂ) ^ n := by
  rw [product_tilt, fairSign_tilt, one_mul]

theorem cos_ne_zero_of_abs_lt {x : ℝ} (hx : |x| < Real.pi / 2) :
    (Real.cos x : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo (abs_lt.mp hx)).ne'

/-- For every positive number of independent signs the tilt is nonzero on
`|t| < π/2` and vanishes at both endpoints. -/
theorem independent_sign_nearest_zeros {n : ℕ} (hn : 0 < n) :
    let Z := tilt (Measure.pi (fun _ : Fin n => fairSignLaw)) (totalCharge n (signCharge 1))
    (∀ t : ℝ, |t| < Real.pi / 2 → Z t ≠ 0) ∧
      Z (Real.pi / 2) = 0 ∧ Z (-(Real.pi / 2)) = 0 := by
  dsimp only
  constructor
  · intro t ht
    rw [independent_sign_tilt]
    exact pow_ne_zero _ (cos_ne_zero_of_abs_lt ht)
  · simp [independent_sign_tilt, Real.cos_pi_div_two, Nat.ne_of_gt hn]

/-- Rescaling a single sign by a positive integer `n` gives a nonvanishing tilt
on `|t| < π/(2n)` with zeros at both endpoints. -/
theorem rescaled_sign_nearest_zeros {n : ℕ} (hn : 0 < n) :
    let Z := tilt fairSignLaw (signCharge (n : ℝ))
    let r := Real.pi / (2 * (n : ℝ))
    (∀ t : ℝ, |t| < r → Z t ≠ 0) ∧ Z r = 0 ∧ Z (-r) = 0 := by
  dsimp only
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hz : tilt fairSignLaw (signCharge (n : ℝ)) (Real.pi / (2 * (n : ℝ))) = 0 :=
    T002_10.abstract_positive_weight_zeros_and_shrinking_radius.2.2.1 _ hn'
  refine ⟨?_, hz, ?_⟩
  · intro t ht
    apply (fairSign_tilt _ _).trans_ne
    apply cos_ne_zero_of_abs_lt
    rw [abs_mul, abs_of_pos hn']
    have h := (lt_div_iff₀ (mul_pos (by norm_num) hn')).mp ht
    linarith only [h]
  · simpa only [fairSign_tilt, mul_neg, Real.cos_neg] using hz

/-- The nonvanishing interval and a zero at its nonnegative endpoint determine
the distance to the nearest real zero. -/
theorem zeroDistance_of_first_zero {F : ℝ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hfree : ∀ t : ℝ, |t| < r → F t ≠ 0) (hend : F r = 0) :
    zeroDistance F = ENNReal.ofReal r := by
  apply le_antisymm
  · calc
      zeroDistance F ≤ edist r 0 := iInf_le _ (⟨r, hend⟩ : {t // F t = 0})
      _ = ENNReal.ofReal r := by rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg hr]
  · apply le_iInf
    intro t
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt fun h => hfree t h t.property)

/-- For positive `n`, the exact nearest-zero distances for independent fair signs and
for a single rescaled fair sign. -/
theorem sign_zeroDistance_comparison {n : ℕ} (hn : 0 < n) :
    zeroDistance (tilt (Measure.pi (fun _ : Fin n => fairSignLaw))
      (totalCharge n (signCharge 1))) = ENNReal.ofReal (Real.pi / 2) ∧
    zeroDistance (tilt fairSignLaw (signCharge (n : ℝ))) =
      ENNReal.ofReal (Real.pi / (2 * (n : ℝ))) := by
  obtain ⟨hI, hzI, _⟩ := independent_sign_nearest_zeros hn
  obtain ⟨hR, hzR, _⟩ := rescaled_sign_nearest_zeros hn
  exact ⟨zeroDistance_of_first_zero (by positivity) hI hzI,
    zeroDistance_of_first_zero (by positivity) hR hzR⟩

@[simp] theorem abs_signCharge (a : ℝ) (b : Bool) : |signCharge a b| = |a| := by
  cases b <;> simp [signCharge]

/-- The expected absolute charge of a single rescaled sign is its amplitude in absolute value. -/
theorem fairSign_abs_moment (a : ℝ) :
    (∫ b, |signCharge a b| ∂fairSignLaw) = |a| := by
  simp only [abs_signCharge, integral_const, probReal_univ, one_smul]

/-- Each amplitude of the fair sign has zero mean. -/
theorem fairSign_mean (a : ℝ) : (∫ b, signCharge a b ∂fairSignLaw) = 0 := by
  have hint (b : Bool) :
      Integrable (signCharge a) ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [fairSignLaw, integral_add_measure (hint false) (hint true), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [signCharge]

/-- The fair unit sign has second moment one. -/
theorem fairSign_unit_second_moment :
    (∫ b, (signCharge 1 b) ^ 2 ∂fairSignLaw) = 1 := by
  have h (b : Bool) : (signCharge 1 b) ^ 2 = 1 := by cases b <;> norm_num [signCharge]
  simp only [h, integral_const, probReal_univ, one_smul]

/-- Moment-radius comparison for the same two laws as in `sign_zeroDistance_comparison`. -/
theorem sign_moment_radius_comparison :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      let A := ∫ x, |totalCharge n (signCharge 1) x| ∂(productLaw fairSignLaw n)
      (1 / (C * Real.sqrt n + 1) ≤ 1 / (A + 1) ∧
        1 / (A + 1) ≤ 1 / (c * Real.sqrt n + 1)) ∧
      1 / ((∫ b, |signCharge (n : ℝ) b| ∂fairSignLaw) + 1) = 1 / ((n : ℝ) + 1) := by
  obtain ⟨c, hc, C, hC, h⟩ := centered_radius_bounds (μ := fairSignLaw) (q := signCharge 1)
    Measurable.of_discrete (M := 1) (fun b => by simp)
    (fairSign_mean 1) (by rw [fairSign_unit_second_moment]; norm_num)
  exact ⟨c, hc, C, hC, fun n hn => ⟨h n hn, by rw [fairSign_abs_moment, Nat.abs_cast]⟩⟩

/-- With unit probability normalization the unconditional T002-10 radius is
`1 / (1 + E|S|)`. Its two bounds involve only one-copy moments. -/
theorem product_radius_comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} (hq : Integrable q μ) {n : ℕ} (hn : n ≠ 0) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let A := ∫ x, |totalCharge n q x| ∂ν
    1 / (n * (∫ x, |q x| ∂μ) + 1) ≤ 1 / (A + 1) ∧
      1 / (A + 1) ≤ 1 / (n * |∫ x, q x ∂μ| + 1) ∧
      (∀ t : ℝ, |t| < 1 / (A + 1) → tilt ν (totalCharge n q) t ≠ 0) ∧
      zeroDistance (tilt ν (totalCharge n q)) = zeroDistance (tilt μ q) := by
  intro ν A
  obtain ⟨hl, hu⟩ := iidLinearMomentBounds hq n
  have ha : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  exact ⟨one_div_le_one_div_of_le (by linarith) (add_le_add_left hu 1),
    one_div_le_one_div_of_le (by positivity) (add_le_add_left hl 1),
    (product_radius hq n).2, product_zeroDistance μ q hn⟩

/-- A charge that vanishes almost surely has zero product moment and constant unit tilt. -/
theorem ae_zero_product {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q : α → ℝ} (hq : q =ᵐ[μ] 0) (n : ℕ) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    (∫ x, |totalCharge n q x| ∂ν) = 0 ∧ ∀ t, tilt ν (totalCharge n q) t = 1 := by
  intro ν
  have hi : Integrable q μ := (integrable_zero _ _ _).congr hq.symm
  have hm : (∫ x, |q x| ∂μ) = 0 := by
    calc
      _ = ∫ _ : α, (0 : ℝ) ∂μ := integral_congr_ae (hq.mono fun x hx => by simp [hx])
      _ = _ := by simp
  constructor
  · have hu := (iidLinearMomentBounds hi n).2
    rw [hm, mul_zero] at hu
    exact le_antisymm hu (integral_nonneg fun _ => abs_nonneg _)
  · intro t
    rw [product_tilt]
    have ht : tilt μ q t = 1 := by
      calc
        _ = ∫ _ : α, (1 : ℂ) ∂μ := integral_congr_ae (hq.mono fun x hx => by simp [hx])
        _ = _ := by simp
    rw [ht, one_pow]

def t002_22_provenance : LeanProvenance where
  localDecl := ``product_radius_comparison
  sources := [
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.Z },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.gaugeRate },
    { moduleName := `YM.Massive.Finite.Core, declaration := ``YM.Massive.Regulator.partition },
    { moduleName := `YM.Wilson.Law, declaration := ``YM.Wilson.prior },
    { moduleName := `YM.QCD.Group, declaration := ``YM.QCD.su },
    { moduleName := `YM.QCD.Lattice.Stencil, declaration := ``YM.QCD.Lat.Grid },
    { moduleName := `YM.Lattice.Site, declaration := ``YM.Lattice.Side }
  ]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

run_cmd do
  for source in t002_22_provenance.sources do checkSource source


end LeanHEP.Topics.ContinuumQCD.Extensions.T002_22
