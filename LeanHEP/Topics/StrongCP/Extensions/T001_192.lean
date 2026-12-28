import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Convert
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Probability.Moments.Variance
import LeanHEP.Common.Provenance

/-!
# Finite-volume response to a bounded local angle

We consider finite product measures and a real bounded charge. In the exponent the
angle enters as +i g Q. The derivative at zero is i times the connected second
moment per unit volume whenever the unperturbed partition function is nonzero.
A single compact U(1) plaquette with four independent Haar links realizes a
noninteger, reflection-odd flux. Its response is i/2.

The finite-volume bounds below control the total phase width, or each on-site
phase width when the reference measure and the weight factorize. The boundary
cancellation assumes a factorized interior and exterior. These hypotheses
describe special cases of the local-expectation problem in Ai:2024cnp,
cpconservation.tex lines 585–640. The comparison with a finite open region
also uses reply_to_recents.tex lines 317–345.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_192

noncomputable section Main
open MeasureTheory MeasureTheory.Measure Filter Topology


/-- A lower bound on the real exponent and a total phase width below π/2 give a positive lower bound on the partition norm. -/
theorem partition_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (H : X → ℂ) {a b : ℝ} (hint : Integrable (fun x => Complex.exp (H x)) μ)
    (hre : ∀ᵐ x ∂μ, -a ≤ (H x).re) (him : ∀ᵐ x ∂μ, |(H x).im| ≤ b)
    (hb : b ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.exp (-a) * Real.cos b ∧
      Real.exp (-a) * Real.cos b ≤ ‖∫ x, Complex.exp (H x) ∂μ‖ := by
  have hc : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
  refine ⟨mul_pos (Real.exp_pos _) hc, ?_⟩
  have hr : Integrable (fun x => (Complex.exp (H x)).re) μ := hint.re
  calc
    Real.exp (-a) * Real.cos b = ∫ _ : X, Real.exp (-a) * Real.cos b ∂μ := by simp
    _ ≤ ∫ x, (Complex.exp (H x)).re ∂μ := by
      apply integral_mono_ae (integrable_const _) hr
      filter_upwards [hre, him] with x hx hy
      rw [Complex.exp_re]
      apply mul_le_mul (Real.exp_le_exp.mpr hx) _ hc.le (Real.exp_pos _).le
      rw [← Real.cos_abs (H x).im]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [hb.2, Real.pi_pos]) hy
    _ = (∫ x, Complex.exp (H x) ∂μ).re := integral_re hint
    _ ≤ _ := Complex.re_le_norm _

/-- In a product measure an on-site perturbation has an exact finite-volume partition
function. A symmetric phase sector gives an exponential-in-volume lower bound. -/
theorem onsite_partition_lower {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (H : X → ℂ) {a b : ℝ}
    (hint : Integrable (fun x => Complex.exp (H x)) μ)
    (hre : ∀ᵐ x ∂μ, -a ≤ (H x).re) (him : ∀ᵐ x ∂μ, |(H x).im| ≤ b)
    (hb : b ∈ Set.Ico 0 (Real.pi / 2)) :
    let Z := ∫ x : ι → X, Complex.exp (∑ i, H (x i)) ∂Measure.pi (fun _ : ι => μ)
    (Real.exp (-a) * Real.cos b) ^ Fintype.card ι ≤ ‖Z‖ ∧ Z ≠ 0 := by
  classical
  dsimp only
  have he : (∫ x : ι → X, Complex.exp (∑ i, H (x i)) ∂Measure.pi (fun _ : ι => μ)) =
      (∫ t, Complex.exp (H t) ∂μ) ^ Fintype.card ι := by
    simp_rw [Complex.exp_sum]
    simpa only [Finset.prod_const, Finset.card_univ] using
      (integral_fintype_prod_eq_prod (μ := fun _ : ι => μ) (fun (_ : ι) (x : X) => Complex.exp (H x)))
  rw [he, norm_pow]
  obtain ⟨hp, hlow⟩ := partition_lower μ H hint hre him hb
  exact ⟨pow_le_pow_left₀ hp.le hlow _, pow_ne_zero _ (norm_pos_iff.mp (hp.trans_le hlow))⟩

/-- A bounded local density with total magnitude at most B preserves the
finite-volume zero-free estimate when |g| B plus the original phase width is below π/2. -/
theorem tilted_partition_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (H : X → ℂ) (Q : X → ℝ) (g a b B : ℝ)
    (hint : Integrable (fun x => Complex.exp (H x + Complex.I * (g:ℂ) * (Q x:ℂ))) μ)
    (hre : ∀ᵐ x ∂μ, -a ≤ (H x).re) (him : ∀ᵐ x ∂μ, |(H x).im| ≤ b)
    (hq : ∀ᵐ x ∂μ, |Q x| ≤ B) (hwidth : b + |g| * B ∈ Set.Ico 0 (Real.pi/2)) :
    0 < Real.exp (-a) * Real.cos (b + |g| * B) ∧ Real.exp (-a) * Real.cos (b + |g| * B) ≤
      ‖∫ x, Complex.exp (H x + Complex.I * (g:ℂ) * (Q x:ℂ)) ∂μ‖ := by
  apply partition_lower μ _ hint _ _ hwidth
  · simpa using hre
  · filter_upwards [him, hq] with x hx hy
    simpa [abs_mul] using (abs_add_le (H x).im (g * Q x)).trans
      (add_le_add hx (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hy (abs_nonneg g)))

/-- Finite-volume expectation of an interior observable with a factorized exterior weight. -/
def separatedExpectation {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F O : X → ℂ) (G : Y → ℂ) : ℂ :=
  (∫ z, (O z.1 * F z.1) * G z.2 ∂μ.prod ν) / ∫ z, F z.1 * G z.2 ∂μ.prod ν

/-- If the interior weight, the inserted interior weight and the exterior weight are integrable,
the exterior factor cancels whenever both partition factors are nonzero. -/
theorem separatedExpectation_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    (F O : X → ℂ) (G : Y → ℂ) (_hF : Integrable F μ) (_hOF : Integrable (fun x => O x * F x) μ)
    (_hG : Integrable G ν) (hF : (∫ x, F x ∂μ) ≠ 0) (hG : (∫ y, G y ∂ν) ≠ 0) :
    (∫ z, F z.1 * G z.2 ∂μ.prod ν) ≠ 0 ∧
    separatedExpectation μ ν F O G = (∫ x, O x * F x ∂μ) / ∫ x, F x ∂μ := by
  unfold separatedExpectation
  rw [integral_prod_mul, integral_prod_mul (fun x => O x * F x) G]
  exact ⟨mul_ne_zero hF hG, mul_div_mul_right _ _ hG⟩

/-- Exterior sigma-finite measure spaces, sizes and weights may vary with the index.
In the factorized case, an eventually nonzero exterior partition leaves the local
expectation exactly constant at all sufficiently large sizes. -/
theorem separatedExpectation_tendsto {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (F O : X → ℂ) (hF : Integrable F μ)
    (hOF : Integrable (fun x => O x * F x) μ) (hzF : (∫ x, F x ∂μ) ≠ 0)
    (Y : ℕ → Type*) [∀ n, MeasurableSpace (Y n)] (ν : ∀ n, Measure (Y n))
    [∀ n, SigmaFinite (ν n)] (G : ∀ n, Y n → ℂ)
    (hG : ∀ᶠ n in atTop, Integrable (G n) (ν n) ∧ (∫ y, G n y ∂(ν n)) ≠ 0) :
    Tendsto (fun n => separatedExpectation μ (ν n) F O (G n)) atTop
      (𝓝 ((∫ x, O x * F x ∂μ) / ∫ x, F x ∂μ)) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  exact hG.mono fun n hn => (separatedExpectation_eq μ (ν n) F O (G n) hF hOF hn.1 hzF hn.2).2.symm

/-- A constant negative real on-site action of arbitrarily small magnitude gives
nonzero partition functions at every finite volume and a zero infinite-volume limit. -/
theorem onsite_negative_constant {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {a : ℝ} (ha : 0 < a) :
    let Z := fun n : ℕ => ∫ _ : Fin n → X, Complex.exp (∑ _i : Fin n, ((-a : ℝ) : ℂ))
      ∂Measure.pi (fun _ : Fin n => μ)
    (∀ n, Z n ≠ 0) ∧ Tendsto Z atTop (𝓝 0) := by
  dsimp only
  have he (n : ℕ) : (∫ _ : Fin n → X, Complex.exp (∑ _i : Fin n, ((-a:ℝ):ℂ))
      ∂Measure.pi (fun _ : Fin n => μ)) = (Real.exp (-a) : ℂ)^n := by
    simp only [Complex.exp_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_const,
      probReal_univ, one_smul, Complex.ofReal_exp]
  simp_rw [he]
  refine ⟨fun n => pow_ne_zero n (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'), ?_⟩
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)

section Analytic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {F : X → ℂ} {Q : X → ℝ} {B : ℝ}

/-- The real-parameter Fourier tilt of a complex density. -/
noncomputable def tilt (μ : Measure X) (F : X → ℂ) (Q : X → ℝ) (t : ℝ) : ℂ :=
  ∫ x, F x * Complex.exp ((t * Q x : ℝ) * Complex.I) ∂μ

@[simp] theorem tilt_zero : tilt μ F Q 0 = ∫ x, F x ∂μ := by simp [tilt]

theorem phase_derivative (f : ℂ) (q t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f * Complex.exp ((s * q : ℝ) * Complex.I))
      (Complex.I * (q * f) * Complex.exp ((t * q : ℝ) * Complex.I)) t := by
  convert (((((hasDerivAt_id t).mul_const q).ofReal_comp.mul_const Complex.I).cexp).const_mul f) using 1 <;>
    simp [id_eq, Complex.ofReal_mul, mul_assoc, mul_comm, mul_left_comm]

theorem hasDerivAt_tilt (hF : Integrable F μ) (hQ : Measurable Q)
    (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) (t : ℝ) :
    HasDerivAt (tilt μ F Q) (Complex.I * tilt μ (fun x ↦ Q x * F x) Q t) t := by
  let p := fun (s : ℝ) (x : X) ↦ Complex.exp ((s * Q x : ℝ) * Complex.I)
  have hp (s : ℝ) : Measurable (p s) := by dsimp [p]; fun_prop
  have hn (s : ℝ) (x : X) : ‖p s x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hqc : Measurable (fun x ↦ (Q x : ℂ)) := by fun_prop
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun s x ↦ F x * p s x)
      (F' := fun s x ↦ Complex.I * (Q x * F x) * p s x)
      (bound := fun x ↦ ‖F x‖ * B) (s := Set.univ) (x₀ := t) Filter.univ_mem
      (Eventually.of_forall fun s ↦ hF.aestronglyMeasurable.mul (hp s).aestronglyMeasurable)
      (hF.mul_bdd (hp t).aestronglyMeasurable (Eventually.of_forall fun x ↦ (hn t x).le))
      ((aestronglyMeasurable_const.mul (hqc.aestronglyMeasurable.mul hF.aestronglyMeasurable)).mul
        (hp t).aestronglyMeasurable)
      (hB.mono fun x hx s _ ↦ by
        simpa [norm_mul, hn, Real.norm_eq_abs, mul_comm] using
          mul_le_mul_of_nonneg_left hx (norm_nonneg (F x)))
      (hF.norm.mul_const B)
      (Eventually.of_forall fun x s _ ↦ phase_derivative (F x) (Q x) s)
  change HasDerivAt (fun s ↦ ∫ x, F x * p s x ∂μ)
    (Complex.I * ∫ x, (Q x * F x) * p t x ∂μ) t
  simpa only [mul_assoc, integral_const_mul] using h.2

theorem hasDerivAt_tilt_zero (hF : Integrable F μ) (hQ : Measurable Q)
    (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) :
    HasDerivAt (tilt μ F Q) (Complex.I * ∫ x, Q x * F x ∂μ) 0 := by
  simpa using hasDerivAt_tilt hF hQ hB 0

/-- Derivative of the normalized first moment at zero. -/
theorem hasDerivAt_normalized_zero (hF : Integrable F μ) (hQ : Measurable Q)
    (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) {V : ℂ} (hV : V ≠ 0) (hZ : (∫ x, F x ∂μ) ≠ 0) :
    HasDerivAt (fun t ↦ tilt μ (fun x ↦ Q x * F x) Q t / (V * tilt μ F Q t))
      (Complex.I * ((∫ x, (Q x : ℂ) ^ 2 * F x ∂μ) * (∫ x, F x ∂μ) -
        (∫ x, Q x * F x ∂μ) ^ 2) / (V * (∫ x, F x ∂μ) ^ 2)) 0 := by
  have hQF : Integrable (fun x ↦ Q x * F x) μ :=
    hF.bdd_mul ((Complex.continuous_ofReal.measurable.comp hQ).aestronglyMeasurable)
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hB)
  have hN := hasDerivAt_tilt_zero hQF hQ hB
  have hden := (hasDerivAt_tilt_zero hF hQ hB).const_mul V
  have h := hN.fun_div hden (by simpa using mul_ne_zero hV hZ)
  convert h using 1
  simp only [tilt_zero, ← mul_assoc, ← sq]
  field_simp

theorem normalized_deriv_ne_zero_iff (hF : Integrable F μ) (hQ : Measurable Q)
    (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) {V : ℂ} (hV : V ≠ 0) (hZ : (∫ x, F x ∂μ) ≠ 0) :
    deriv (fun t ↦ tilt μ (fun x ↦ Q x * F x) Q t / (V * tilt μ F Q t)) 0 ≠ 0 ↔
      (∫ x, (Q x : ℂ) ^ 2 * F x ∂μ) * (∫ x, F x ∂μ) ≠ (∫ x, Q x * F x ∂μ) ^ 2 := by
  rw [(hasDerivAt_normalized_zero hF hQ hB hV hZ).deriv]
  simp [hV, hZ, sub_eq_zero]

theorem normalized_deriv_constant (hF : Integrable F μ) (c : ℝ)
    {V : ℂ} (hV : V ≠ 0) (hZ : (∫ x, F x ∂μ) ≠ 0) :
    deriv (fun t ↦ tilt μ (fun x ↦ c * F x) (fun _ ↦ c) t /
      (V * tilt μ F (fun _ ↦ c) t)) 0 = 0 := by
  have hc : ∀ᵐ _ : X ∂μ, |c| ≤ |c| := Eventually.of_forall fun _ ↦ le_rfl
  rw [(hasDerivAt_normalized_zero hF (Q := fun _ ↦ c) measurable_const hc hV hZ).deriv]
  simp only [integral_const_mul, mul_pow]
  ring

/-- The sum of the observables over a finite index set. -/
def totalObservable {J : Type*} (Λ : Finset J) (q : J → X → ℝ) (x : X) : ℝ :=
  ∑ j ∈ Λ, q j x

/-- The volume-normalized derivative expressed as the sum of all connected pair moments. -/
theorem hasDerivAt_normalized_finset {J : Type*} (Λ : Finset J) (hΛ : Λ.Nonempty)
    {q : J → X → ℝ} {b : J → ℝ} (hq : ∀ j ∈ Λ, Measurable (q j))
    (hb : ∀ᵐ x ∂μ, ∀ j ∈ Λ, |q j x| ≤ b j) (hF : Integrable F μ)
    (hZ : (∫ x, F x ∂μ) ≠ 0) :
    HasDerivAt
      (fun t ↦ tilt μ (fun x ↦ totalObservable Λ q x * F x) (totalObservable Λ q) t /
        ((Λ.card : ℂ) * tilt μ F (totalObservable Λ q) t))
      (Complex.I * (∑ j ∈ Λ, ∑ k ∈ Λ,
        ((∫ x, (q j x : ℂ) * q k x * F x ∂μ) * (∫ x, F x ∂μ) -
          (∫ x, (q j x : ℂ) * F x ∂μ) * (∫ x, (q k x : ℂ) * F x ∂μ))) /
        ((Λ.card : ℂ) * (∫ x, F x ∂μ) ^ 2)) 0 := by
  let Q := totalObservable Λ q
  have hQ : Measurable Q := Λ.measurable_fun_sum hq
  have hB : ∀ᵐ x ∂μ, |Q x| ≤ ∑ j ∈ Λ, b j :=
    hb.mono fun x hx ↦ (Finset.abs_sum_le_sum_abs (fun j ↦ q j x) Λ).trans (Finset.sum_le_sum hx)
  have hc : (Λ.card : ℂ) ≠ 0 := by exact_mod_cast hΛ.card_pos.ne'
  have local_mul {G : X → ℂ} (hG : Integrable G μ) (j : J) (hj : j ∈ Λ) :
      Integrable (fun x ↦ (q j x : ℂ) * G x) μ :=
    hG.bdd_mul ((Complex.continuous_ofReal.measurable.comp (hq j hj)).aestronglyMeasurable)
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb.mono (fun x hx ↦ hx j hj))
  have pairs (j : J) (hj : j ∈ Λ) (k : J) (hk : k ∈ Λ) :
      Integrable (fun x ↦ (q j x : ℂ) * q k x * F x) μ := by
    simpa only [mul_assoc] using local_mul (local_mul hF k hk) j hj
  have oneMoment : (∫ x, (Q x : ℂ) * F x ∂μ) = ∑ j ∈ Λ, ∫ x, (q j x : ℂ) * F x ∂μ := by
    simp only [Q, totalObservable, Complex.ofReal_sum, Finset.sum_mul]
    exact integral_finsetSum Λ (local_mul hF)
  have twoMoment : (∫ x, (Q x : ℂ) ^ 2 * F x ∂μ) =
      ∑ j ∈ Λ, ∑ k ∈ Λ, ∫ x, (q j x : ℂ) * q k x * F x ∂μ := by
    simp only [Q, totalObservable, Complex.ofReal_sum, sq, Finset.sum_mul_sum]
    simp only [Finset.sum_mul]
    rw [integral_finsetSum Λ (fun j hj ↦ integrable_finsetSum Λ (pairs j hj))]
    exact Finset.sum_congr rfl fun j hj ↦ integral_finsetSum Λ (pairs j hj)
  have h := hasDerivAt_normalized_zero hF hQ hB hc hZ
  rw [oneMoment, twoMoment, sq (∑ j ∈ Λ, ∫ x, (q j x : ℂ) * F x ∂μ),
      Finset.sum_mul_sum] at h
  simpa only [Finset.sum_sub_distrib, Finset.sum_mul] using h

end Analytic

/-- Four links in cyclic order, all oriented along the boundary of the square. -/
abbrev SquareLinks := (Circle × Circle × Circle) × Circle

/-- Independent normalized Haar measures on the four links. -/
def linkHaar : Measure Circle := haarMeasure ⊤
  deriving IsHaarMeasure

instance : IsProbabilityMeasure linkHaar := ⟨haarMeasure_self⟩

def squareHaar : Measure SquareLinks :=
  (linkHaar.prod (linkHaar.prod linkHaar)).prod linkHaar

instance : IsProbabilityMeasure squareHaar := by unfold squareHaar; infer_instance

def circulation (u : SquareLinks) : Circle :=
  (u.1.1 * u.1.2.1 * u.1.2.2) * u.2

/-- A vertex transformation multiplies an outgoing link by the vertex variable
and an incoming link by its inverse. -/
def vertexTransform (g u : SquareLinks) : SquareLinks :=
  ((g.1.1 * u.1.1 / g.1.2.1, g.1.2.1 * u.1.2.1 / g.1.2.2,
    g.1.2.2 * u.1.2.2 / g.2), g.2 * u.2 / g.1.1)

theorem circulation_vertexTransform (g u : SquareLinks) :
    circulation (vertexTransform g u) = circulation u := by
  unfold circulation vertexTransform
  dsimp only
  simp only [div_eq_mul_inv]
  calc
    _ = (g.1.1 * (g.1.1)⁻¹) * (g.1.2.1 * (g.1.2.1)⁻¹) *
        (g.1.2.2 * (g.1.2.2)⁻¹) * (g.2 * (g.2)⁻¹) *
        (u.1.1 * u.1.2.1 * u.1.2.2 * u.2) := by ac_rfl
    _ = _ := by simp

theorem circulation_inv (u : SquareLinks) : circulation u⁻¹ = (circulation u)⁻¹ := by
  change (u.1.1⁻¹ * u.1.2.1⁻¹ * u.1.2.2⁻¹) * u.2⁻¹ = _
  simp [circulation, mul_comm, mul_left_comm, mul_assoc]

theorem continuous_circulation : Continuous circulation := by unfold circulation; fun_prop

def flux (z : Circle) : ℝ := (z : ℂ).im

@[fun_prop] theorem continuous_flux : Continuous flux := Complex.continuous_im.comp continuous_subtypeVal

theorem flux_inv (z : Circle) : flux z⁻¹ = - flux z := by
  simp [flux]

theorem abs_flux_le_one (z : Circle) : |flux z| ≤ 1 := by
  simpa [flux] using Complex.abs_im_le_norm (z : ℂ)

def squareFlux (u : SquareLinks) : ℝ := flux (circulation u)

theorem squareFlux_vertexTransform (g u : SquareLinks) :
    squareFlux (vertexTransform g u) = squareFlux u := by simp [squareFlux, circulation_vertexTransform]

theorem squareFlux_inv (u : SquareLinks) : squareFlux u⁻¹ = - squareFlux u := by
  simp [squareFlux, circulation_inv, flux_inv]

theorem squareFlux_abs_le_one (u : SquareLinks) : |squareFlux u| ≤ 1 :=
  abs_flux_le_one _

theorem squareFlux_half : ∃ u, squareFlux u = 1 / 2 := by
  refine ⟨((1, 1, 1), Circle.exp (Real.pi / 6)), ?_⟩
  simp only [squareFlux, flux, circulation, mul_one, one_mul, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_six]

/-- The circulation has Haar law: integration over the fourth link absorbs the
product of the other three by translation invariance. -/
theorem integral_circulation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Circle → E) (hf : Continuous f) :
    (∫ u, f (circulation u) ∂squareHaar) = ∫ z, f z ∂linkHaar := by
  have hi : Integrable (fun u => f (circulation u)) squareHaar :=
    (hf.comp continuous_circulation).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold squareHaar at *
  rw [integral_prod _ hi]
  simp [circulation, integral_mul_left_eq_self]

def quarterTurn : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

theorem integral_squareFlux : (∫ u, squareFlux u ∂squareHaar) = 0 := by
  change (∫ u, flux (circulation u) ∂squareHaar) = _
  rw [integral_circulation flux continuous_flux]
  apply integral_eq_zero_of_mul_left_eq_neg (g := (-1 : Circle))
  intro z
  simp [flux]

theorem integral_squareFlux_sq : (∫ u, squareFlux u ^ 2 ∂squareHaar) = 1 / 2 := by
  change (∫ u, (fun z => flux z ^ 2) (circulation u) ∂squareHaar) = _
  rw [integral_circulation (fun z => flux z ^ 2) (continuous_flux.pow 2)]
  have hrot := integral_mul_left_eq_self (μ := linkHaar) (fun z => flux z ^ 2) quarterTurn
  have hre : Continuous (fun z : Circle => (z : ℂ).re ^ 2) :=
    (Complex.continuous_re.comp continuous_subtypeVal).pow 2
  have hsum : (∫ z, ((z : ℂ).re ^ 2 + flux z ^ 2) ∂linkHaar) = 1 := by
    have hpoint (z : Circle) : (z : ℂ).re ^ 2 + flux z ^ 2 = 1 := by
      simpa [flux, Complex.normSq_apply, pow_two] using Circle.normSq_coe z
    simp [hpoint]
  rw [integral_add (f := fun z : Circle => (z : ℂ).re ^ 2) (g := fun z => flux z ^ 2)
    (hre.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_flux.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hsum
  simp only [flux, Circle.coe_mul, show (quarterTurn : ℂ) = Complex.I from rfl,
    Complex.I_mul_im] at hrot
  unfold flux at *
  linarith

/-- The characteristic function of the square flux at real coupling. -/
def squareCharacteristic (t : ℝ) : ℂ :=
  ∫ u, Complex.exp (↑(t * squareFlux u) * Complex.I) ∂squareHaar

theorem squareCharacteristic_eq_cos (t : ℝ) :
    squareCharacteristic t = ↑(∫ z, Real.cos (t * flux z) ∂linkHaar) := by
  let f (z : Circle) := Complex.exp (↑(t * flux z) * Complex.I)
  have hc : Continuous f := by unfold f; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := linkHaar) (HasCompactSupport.of_compactSpace _)
  change (∫ u, f (circulation u) ∂squareHaar) = _
  rw [integral_circulation _ hc]
  apply Complex.ext
  · simpa only [f, RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re,
      Complex.ofReal_re] using (integral_re hi).symm
  · have hs : (∫ z, Real.sin (t * flux z) ∂linkHaar) = 0 := by
      apply integral_eq_zero_of_mul_left_eq_neg (g := (-1 : Circle))
      intro z
      simp [flux]
    simpa only [f, RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, hs] using (integral_im hi).symm

theorem squareCharacteristic_zero : squareCharacteristic 0 = 1 := by
  simp [squareCharacteristic]

theorem squareCharacteristic_even (t : ℝ) :
    squareCharacteristic (-t) = squareCharacteristic t := by simp [squareCharacteristic_eq_cos]

/-- Integrating the global quadratic lower bound on cosine, using the exact
second moment, gives a denominator estimate for real coupling. -/
theorem squareCharacteristic_re_lower (t : ℝ) :
    1 - t ^ 2 / 4 ≤ (squareCharacteristic t).re := by
  have hm : (∫ z, flux z ^ 2 ∂linkHaar) = 1 / 2 :=
    (integral_circulation (fun z => flux z ^ 2) (continuous_flux.pow 2)).symm.trans
      integral_squareFlux_sq
  have hsq : Integrable (fun z => t ^ 2 / 2 * flux z ^ 2) linkHaar :=
    (continuous_const.mul (continuous_flux.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcos : Continuous fun z => Real.cos (t * flux z) := by fun_prop
  rw [squareCharacteristic_eq_cos, Complex.ofReal_re]
  calc
    _ = ∫ z, 1 - t ^ 2 / 2 * flux z ^ 2 ∂linkHaar := by
      rw [integral_sub (integrable_const 1) hsq, integral_const_mul, hm]
      simp
      ring
    _ ≤ _ := by
      apply integral_mono ((integrable_const 1).sub hsq)
        (hcos.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro z
      change 1 - t ^ 2 / 2 * flux z ^ 2 ≤ _
      rw [show t ^ 2 / 2 * flux z ^ 2 = (t * flux z) ^ 2 / 2 by ring]
      exact Real.one_sub_sq_div_two_le_cos

theorem squareCharacteristic_ne_zero_of_abs_lt_two {t : ℝ} (ht : |t| < 2) :
    squareCharacteristic t ≠ 0 := by
  have h := squareCharacteristic_re_lower t
  intro he
  rw [he, Complex.zero_re] at h
  have ht' := abs_lt.mp ht
  nlinarith [mul_pos (sub_pos.mpr ht'.2) (show 0 < 2 + t by linarith [ht'.1])]

/-- The oriented reflection reverses the order of the four links and inverts each link. -/
def reflectSquare (u : SquareLinks) : SquareLinks :=
  ((u.2⁻¹, u.1.2.2⁻¹, u.1.2.1⁻¹), u.1.1⁻¹)

theorem squareFlux_reflectSquare (u : SquareLinks) : squareFlux (reflectSquare u) = -squareFlux u := by
  have he : circulation (reflectSquare u) = (circulation u)⁻¹ := by
    simp [circulation, reflectSquare, mul_comm, mul_left_comm]
  exact (congrArg flux he).trans (flux_inv _)

theorem reflectSquare_involutive : Function.Involutive reflectSquare := by
  intro u
  simp [reflectSquare]

/-- At unit volume and zero coupling, the normalized response of the oriented
square flux is i/2. -/
theorem squareFlux_response :
    HasDerivAt (fun t => tilt squareHaar (fun x => (squareFlux x : ℂ)) squareFlux t /
      squareCharacteristic t) (Complex.I / 2) 0 := by
  have hq : Measurable squareFlux := (continuous_flux.comp continuous_circulation).measurable
  have h := hasDerivAt_normalized_zero (μ := squareHaar) (F := fun _ => 1)
    (integrable_const _) hq (Eventually.of_forall squareFlux_abs_le_one) (V := (1:ℂ))
    one_ne_zero (by simp)
  have hm : (∫ x, (squareFlux x : ℂ) ∂squareHaar) = 0 := by
    rw [integral_complex_ofReal, integral_squareFlux, Complex.ofReal_zero]
  have hs : (∫ x, (squareFlux x : ℂ)^2 ∂squareHaar) = 1/2 := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, integral_squareFlux_sq]
    norm_num
  have hz (t : ℝ) : tilt squareHaar (fun _ => 1) squareFlux t = squareCharacteristic t := by
    simp [tilt, squareCharacteristic]
  simpa only [mul_one, hm, hs, hz, integral_const, probReal_univ, one_smul, one_mul, one_pow, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero, div_one, mul_one_div] using h

/-- Lattice sites and positively oriented circle links. Two distinct axes specify a plaquette. -/
abbrev LatticeSite (d : ℕ) := Fin d → ℤ
abbrev LatticeLinks (d : ℕ) := LatticeSite d → Fin d → Circle

def latticeStep {d : ℕ} (x : LatticeSite d) (j : Fin d) : LatticeSite d :=
  x + Pi.single j 1

theorem latticeStep_comm {d : ℕ} (x : LatticeSite d) (j k : Fin d) :
    latticeStep (latticeStep x j) k = latticeStep (latticeStep x k) j := by
  unfold latticeStep
  ac_rfl

/-- Gauge transformation on each oriented link, with the terminal vertex at x+e_j. -/
def latticeVertexTransform {d : ℕ} (g : LatticeSite d → Circle) (u : LatticeLinks d) :
    LatticeLinks d := fun x j => g x * u x j / g (latticeStep x j)

/-- Counterclockwise traversal of one elementary coordinate plaquette. -/
def plaquetteLinks {d : ℕ} (u : LatticeLinks d) (x : LatticeSite d) (j k : Fin d) : SquareLinks :=
  ((u x j, u (latticeStep x j) k, (u (latticeStep x k) j)⁻¹), (u x k)⁻¹)

theorem plaquetteLinks_vertexTransform {d : ℕ} (g : LatticeSite d → Circle)
    (u : LatticeLinks d) (x : LatticeSite d) (j k : Fin d) :
    plaquetteLinks (latticeVertexTransform g u) x j k =
    vertexTransform ((g x, g (latticeStep x j), g (latticeStep (latticeStep x j) k)), g (latticeStep x k))
      (plaquetteLinks u x j k) := by
  unfold plaquetteLinks latticeVertexTransform vertexTransform
  simp only [latticeStep_comm x k j]
  congr 1 <;> simp [div_eq_mul_inv, mul_comm, mul_assoc]

/-- Imaginary part of the U(1) holonomy on the oriented jk face at x. -/
def localFlux {d : ℕ} (u : LatticeLinks d) (x : LatticeSite d) (j k : Fin d) : ℝ :=
  squareFlux (plaquetteLinks u x j k)

theorem localFlux_gauge_invariant {d : ℕ} (g : LatticeSite d → Circle) (u : LatticeLinks d)
    (x : LatticeSite d) (j k : Fin d) :
    localFlux (latticeVertexTransform g u) x j k = localFlux u x j k := by
  simp only [localFlux, plaquetteLinks_vertexTransform, squareFlux_vertexTransform]

theorem localFlux_abs_le_one {d : ℕ} (u : LatticeLinks d) (x : LatticeSite d) (j k : Fin d) :
    |localFlux u x j k| ≤ 1 := squareFlux_abs_le_one _

theorem localFlux_swap_axes {d : ℕ} (u : LatticeLinks d) (x : LatticeSite d) (j k : Fin d) :
    localFlux u x k j = -localFlux u x j k := by
  have he : plaquetteLinks u x k j = reflectSquare (plaquetteLinks u x j k) := by
    simp [plaquetteLinks, reflectSquare]
  exact (congrArg squareFlux he).trans (squareFlux_reflectSquare _)

/-- The density uses the same translated rule at each site. -/
theorem localFlux_translate {d : ℕ} (u : LatticeLinks d) (a x : LatticeSite d) (j k : Fin d) :
    localFlux (fun y k => u (a+y) k) x j k = localFlux u (a+x) j k := by
  simp [localFlux, plaquetteLinks, latticeStep, add_assoc]

/-- Uniform deterministic bound for the total flux in a finite region. -/
theorem sum_localFlux_abs_le_card {d : ℕ} (u : LatticeLinks d) (Λ : Finset (LatticeSite d))
    (j k : Fin d) : |∑ x ∈ Λ, localFlux u x j k| ≤ Λ.card := by
  calc
    _ ≤ ∑ x ∈ Λ, |localFlux u x j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Λ, (1:ℝ) := Finset.sum_le_sum fun x _ => localFlux_abs_le_one u x j k
    _ = _ := by simp

section Variance
open ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Ω → ℝ} {B : ℝ}

/-- The centered second moment vanishes precisely for observables that are constant
almost everywhere. -/
theorem momentDifference_eq_zero_iff (hQ : Measurable Q)
    (hB : ∀ᵐ ω ∂μ, |Q ω| ≤ B) :
    (∫ ω, Q ω ^ 2 ∂μ) - (∫ ω, Q ω ∂μ) ^ 2 = 0 ↔
      ∃ c : ℝ, ∀ᵐ ω ∂μ, Q ω = c := by
  have hL : MemLp Q 2 μ := MemLp.of_bound hQ.aestronglyMeasurable B hB
  constructor
  · intro h
    refine ⟨∫ ω, Q ω ∂μ, ae_eq_integral_of_variance_eq_zero hL ?_⟩
    exact (variance_eq_sub hL).trans h
  · rintro ⟨c, hc⟩
    have hc₂ : (fun ω => Q ω ^ 2) =ᵐ[μ] fun _ => c ^ 2 := by
      filter_upwards [hc] with ω hω using congrArg (fun x : ℝ => x ^ 2) hω
    rw [integral_congr_ae hc₂, integral_congr_ae hc]
    simp


end Variance

/-- For a probability weight the connected response vanishes precisely when
the total charge is constant almost everywhere. -/
theorem probability_response_eq_zero_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {Q : X → ℝ} (hQ : Measurable Q) {B : ℝ} (hB : ∀ᵐ x ∂μ, |Q x| ≤ B)
    {V : ℂ} (hV : V ≠ 0) :
    deriv (fun t => tilt μ (fun x => (Q x:ℂ)) Q t / (V * tilt μ (fun _ => 1) Q t)) 0 = 0 ↔
      ∃ c : ℝ, ∀ᵐ x ∂μ, Q x = c := by
  have H := hasDerivAt_normalized_zero (F := fun _ => 1) (integrable_const _) hQ hB hV (by simp)
  have he (f : X → ℝ) : (∫ x, (f x:ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ):ℂ) := integral_complex_ofReal
  have e₂ : (∫ x, (Q x:ℂ)^2 ∂μ) = ((∫ x, Q x ^ 2 ∂μ : ℝ):ℂ) := by
    simp_rw [← Complex.ofReal_pow]
    exact he _
  simp only [mul_one, integral_const, probReal_univ, one_smul, one_pow, e₂, he] at H
  rw [H.deriv, div_eq_zero_iff, or_iff_left hV, mul_eq_zero,
    or_iff_right Complex.I_ne_zero, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_eq_zero]
  exact momentDifference_eq_zero_iff hQ hB


/-- Literature coordinate for the finite-lattice extension. -/
def partitionProvenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_192.tilted_partition_lower"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 154
    lineEnd := 160
    latexLabel := some "partition:function:sectors"
  }
  assumptions := []
  validityLimits := []
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Literature coordinate for the finite-lattice extension. -/
def localExpectationProvenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-13"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_192.separatedExpectation_eq"
  kind := .equation
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "cpconservation.tex"
    lineStart := 634
    lineEnd := 638
    latexLabel := some "exp:val:local"
  }
  assumptions := ["Ai:2024cnp#ASSUMP-02", "Ai:2024cnp#ASSUMP-03", "Ai:2024cnp#ASSUMP-04", "Ai:2024cnp#ASSUMP-05"]
  validityLimits := ["Ai:2024cnp#LIMIT-04", "Ai:2024cnp#LIMIT-05"]
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end Main
end LeanHEP.Topics.StrongCP.Extensions.T001_192
