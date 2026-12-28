import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.ProductMeasure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.LocallyUniformLimit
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
# Boundary limits and response to a bounded local angle

We consider a bounded measurable real charge Q and the tilt exp(i g Q). For an
integrable weight with nonzero normalization and nonzero volume, the derivative
of the mean charge density at zero is i times its connected second moment per
unit volume. A single U(1) plaquette with four independent Haar links realizes
a noninteger, reflection-odd flux with response i/2.

For translates of a finite table of weak finite-range interactions under a
homogeneous product probability measure, we compare bounded measurable local
observables in centered cubes. The boundary prescriptions fix exterior spins,
omit crossing interactions, or identify opposite sides periodically. Expansion
of the finite product into moments gives a deletion recursion on the overlap
graph. This yields a zero-free disk and exponential decay of boundary dependence.
If the tilted perturbations obey the same smallness bound on a complex disk about
zero, the real-angle derivative at zero is i times the limit of finite open-box
connected correlations with total charge. For plaquettes in a single coordinate
plane with independent Haar links, the weak-coupling limit is the normalized
one-face Haar mean. Its derivative in the real angle at zero is i/2.

These finite-lattice extensions concern the local-expectation and boundary
arguments in Ai:2024cnp, cpconservation.tex lines 585–640 and
reply_to_recents.tex lines 317–345.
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

/-- For a measurable, almost everywhere bounded real observable on a probability space, its
centered second moment vanishes precisely when it is almost everywhere constant. -/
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

/-- For a bounded measurable real charge on a probability space and nonzero volume, the connected
response vanishes precisely when the charge is almost everywhere constant. -/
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


/-!
## Local measures and the deletion of connected sets of interactions

In the finite product expansion, the moment of two disjoint sets of interactions factors when their coordinate supports are disjoint. Deleting a distinguished interaction therefore gives a recursion over its connected component in the overlap graph. The bounds below apply to complex perturbations of the unit weight.
-/

open ProbabilityTheory

section Moments

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The integrated product associated to a finite family of labels. -/
noncomputable def subsetMoment (μ : Measure Ω) (f : ι → Ω → ℂ) (A : Finset ι) : ℂ :=
  ∫ x, ∏ i ∈ A, f i x ∂μ

@[simp] theorem subsetMoment_empty (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → ℂ) :
    subsetMoment μ f ∅ = 1 := by simp [subsetMoment]

omit [MeasurableSpace Ω] in
theorem product_norm_bound (A : Finset ι) (f : ι → Ω → ℂ) (b : ι → ℝ)
    (hb : ∀ i ∈ A, ∀ x, ‖f i x‖ ≤ b i) (x : Ω) : ‖∏ i ∈ A, f i x‖ ≤ ∏ i ∈ A, b i := by
  rw [Complex.norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i hi ↦ hb i hi x)

theorem subsetMoment_norm_le (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → ℂ)
    (A : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ A, ∀ x, ‖f i x‖ ≤ b i) :
    ‖subsetMoment μ f A‖ ≤ ∏ i ∈ A, b i := by
  simpa [subsetMoment] using norm_integral_le_of_norm_le_const
    (μ := μ) (Filter.Eventually.of_forall (product_norm_bound A f b hb))

/-- Finite expansion of the product integral in its subset moments. -/
theorem integral_prod_one_add_eq_sum_subsetMoment (μ : Measure Ω) [IsFiniteMeasure μ]
    (S : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ S, Measurable (f i))
    (b : ι → ℝ) (hb : ∀ i ∈ S, ∀ x, ‖f i x‖ ≤ b i) :
    (∫ x, ∏ i ∈ S, (1 + f i x) ∂μ) = ∑ A ∈ S.powerset, subsetMoment μ f A := by
  simp_rw [Finset.prod_one_add]
  apply integral_finsetSum
  intro A hA
  have hAS := Finset.mem_powerset.mp hA
  exact ⟨(A.measurable_prod (fun i hi ↦ hf i (hAS hi))).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded <| Filter.Eventually.of_forall
      (product_norm_bound A f b (fun i hi ↦ hb i (hAS hi)))⟩

section Coordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  {X : κ → Type*} [∀ j, MeasurableSpace (X j)]

/-- The product of restricted functions can be evaluated on the union of their coordinates. -/
def groupedProduct (A : Finset ι) (K : ι → Finset κ)
    (g : (i : ι) → ((j : K i) → X j) → ℂ) (x : (j : A.biUnion K) → X j) : ℂ :=
  ∏ i ∈ A.attach, g i (fun j ↦ x ⟨j, Finset.mem_biUnion.mpr ⟨i, i.property, j.property⟩⟩)

omit [Fintype κ] in
theorem measurable_groupedProduct (A : Finset ι) (K : ι → Finset κ)
    (g : (i : ι) → ((j : K i) → X j) → ℂ) (hg : ∀ i, Measurable (g i)) :
    Measurable (groupedProduct A K g) := by
  apply Finset.measurable_prod
  intro i hi
  exact (hg i).comp (Measurable.of_eval fun j ↦ measurable_pi_apply _)

omit [Fintype κ] [∀ j, MeasurableSpace (X j)] in
theorem groupedProduct_restrict (A : Finset ι) (K : ι → Finset κ)
    (g : (i : ι) → ((j : K i) → X j) → ℂ) (x : (j : κ) → X j) :
    groupedProduct A K g (fun j ↦ x j) = ∏ i ∈ A, g i (fun j ↦ x j) :=
  A.prod_attach (fun i ↦ g i (fun j ↦ x j))

/-- Moments multiply for disjoint groups of labels supported on disjoint coordinate unions. -/
theorem subsetMoment_union_of_disjoint_coordinates [DecidableEq ι]
    (ν : (j : κ) → Measure (X j)) [∀ j, IsProbabilityMeasure (ν j)]
    (A B : Finset ι) (K : ι → Finset κ)
    (g : (i : ι) → ((j : K i) → X j) → ℂ) (hg : ∀ i, Measurable (g i))
    (hAB : Disjoint A B) (hK : Disjoint (A.biUnion K) (B.biUnion K)) :
    let f := fun i (x : (j : κ) → X j) ↦ g i (fun j ↦ x j)
    subsetMoment (Measure.pi ν) f (A ∪ B) =
      subsetMoment (Measure.pi ν) f A * subsetMoment (Measure.pi ν) f B := by
  dsimp only
  have hi : iIndepFun (fun (j : κ) (x : (k : κ) → X k) ↦ x j) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have h := (hi.indepFun_finset _ _ hK (fun j ↦ measurable_pi_apply j)).comp
    (measurable_groupedProduct A K g hg) (measurable_groupedProduct B K g hg)
  have hm (C : Finset ι) : Measurable
      (fun x : (k : κ) → X k ↦ groupedProduct C K g (fun j ↦ x j)) :=
    (measurable_groupedProduct C K g hg).comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  simpa only [subsetMoment, Finset.prod_union hAB, Function.comp_apply,
    groupedProduct_restrict] using
    h.integral_fun_mul_eq_mul_integral (hm A).aestronglyMeasurable (hm B).aestronglyMeasurable

end Coordinates

end Moments


section RootedComponents

variable {V : Type*}

/-- A directed path from the root using only vertices of the finite set. -/
inductive RootedReach (Adj : V → V → Prop) (U : Finset V) (x : V) : V → Prop
  | root (hx : x ∈ U) : RootedReach Adj U x x
  | step {a y : V} (ha : RootedReach Adj U x a) (hy : y ∈ U) (hay : Adj a y) :
      RootedReach Adj U x y

theorem RootedReach.mem {Adj : V → V → Prop} {U : Finset V} {x y : V}
    (h : RootedReach Adj U x y) : y ∈ U := by cases h <;> assumption

theorem RootedReach.mono {Adj : V → V → Prop} {U U' : Finset V} {x y : V}
    (h : RootedReach Adj U x y) (hsub : U ⊆ U') : RootedReach Adj U' x y := by
  induction h with
  | root hx => exact .root (hsub hx)
  | step _ hy hay ih => exact .step ih (hsub hy) hay

variable [DecidableEq V]

/-- Root components allowed in the deletion of a finite collection of indices. -/
noncomputable def rootedClusterIndices (Adj : V → V → Prop) (S : Finset V) (x : V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter fun C => x ∈ C ∧ ∀ y ∈ C, RootedReach Adj C x y

/-- The part of the ambient set outside the cluster and all its outgoing neighbors. -/
noncomputable def rootedExterior (Adj : V → V → Prop) (S C : Finset V) : Finset V := by
  classical
  exact S.filter fun y => y ∉ C ∧ ∀ a ∈ C, ¬ Adj a y

/-- The finite partition sum over all subsets of the index set. -/
noncomputable def rootedPartitionSum (m : Finset V → ℂ) (S : Finset V) : ℂ :=
  ∑ U ∈ S.powerset, m U

theorem mem_rootedClusterIndices {Adj : V → V → Prop} {S C : Finset V} {x : V} :
    C ∈ rootedClusterIndices Adj S x ↔ C ⊆ S ∧ x ∈ C ∧ ∀ y ∈ C, RootedReach Adj C x y := by
  classical
  simp [rootedClusterIndices]

theorem mem_rootedExterior {Adj : V → V → Prop} {S C : Finset V} {y : V} :
    y ∈ rootedExterior Adj S C ↔ y ∈ S ∧ y ∉ C ∧ ∀ a ∈ C, ¬ Adj a y := by
  classical
  simp [rootedExterior]

theorem rootedExterior_subset_erase (Adj : V → V → Prop) (S : Finset V) (x : V)
    (C : Finset V) (hC : C ∈ rootedClusterIndices Adj S x) : rootedExterior Adj S C ⊆ S.erase x := by
  intro y hy
  obtain ⟨hyS, hyC, _⟩ := mem_rootedExterior.mp hy
  exact Finset.mem_erase.mpr ⟨fun h => hyC (h ▸ (mem_rootedClusterIndices.mp hC).2.1), hyS⟩

noncomputable def rootedPart (Adj : V → V → Prop) (U : Finset V) (x : V) : Finset V := by
  classical
  exact U.filter (RootedReach Adj U x)

omit [DecidableEq V] in
theorem mem_rootedPart {Adj : V → V → Prop} {U : Finset V} {x y : V} :
    y ∈ rootedPart Adj U x ↔ RootedReach Adj U x y := by
  classical
  exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨h.mem, h⟩⟩

omit [DecidableEq V] in
theorem rootedPart_subset (Adj : V → V → Prop) (U : Finset V) (x : V) :
    rootedPart Adj U x ⊆ U := fun _ h => (mem_rootedPart.mp h).mem

theorem rootedPart_mem {Adj : V → V → Prop} {S U : Finset V} {x : V}
    (hUS : U ⊆ S) (hx : x ∈ U) : rootedPart Adj U x ∈ rootedClusterIndices Adj S x := by
  apply mem_rootedClusterIndices.mpr
  refine ⟨(rootedPart_subset Adj U x).trans hUS, mem_rootedPart.mpr (.root hx), ?_⟩
  intro y hy
  replace hy := mem_rootedPart.mp hy
  induction hy with
  | root hx => exact .root (mem_rootedPart.mpr (.root hx))
  | step ha hy hay ih => exact .step ih (mem_rootedPart.mpr (.step ha hy hay)) hay

theorem rootedRest_subset {Adj : V → V → Prop} {U S : Finset V} {x : V}
    (hUS : U ⊆ S) : U \ rootedPart Adj U x ⊆ rootedExterior Adj S (rootedPart Adj U x) := by
  intro y hy
  obtain ⟨hyU, hyP⟩ := Finset.mem_sdiff.mp hy
  apply mem_rootedExterior.mpr
  exact ⟨hUS hyU, hyP, fun a ha hay => hyP (mem_rootedPart.mpr (.step (mem_rootedPart.mp ha) hyU hay))⟩

theorem rootedPart_union {Adj : V → V → Prop} {S C D : Finset V} {x : V}
    (hC : C ∈ rootedClusterIndices Adj S x) (hD : D ⊆ rootedExterior Adj S C) :
    rootedPart Adj (C ∪ D) x = C := by
  obtain ⟨_, hx, hreach⟩ := mem_rootedClusterIndices.mp hC
  ext y
  rw [mem_rootedPart]
  constructor
  · intro h
    induction h with
    | root _ => exact hx
    | step _ hy hay ih =>
      rcases Finset.mem_union.mp hy with hyC | hyD
      · exact hyC
      · exact False.elim ((mem_rootedExterior.mp (hD hyD)).2.2 _ ih hay)
  · intro h
    exact (hreach y h).mono Finset.subset_union_left

theorem disjoint_rooted_rest {Adj : V → V → Prop} {S C D : Finset V}
    (hD : D ⊆ rootedExterior Adj S C) : Disjoint C D :=
  Finset.disjoint_left.mpr fun _ hyC hyD => (mem_rootedExterior.mp (hD hyD)).2.1 hyC

/-- Splitting a subset at the component of its distinguished vertex gives the exact deletion
recurrence. Separation of the two factors is the only condition on their weights. -/
theorem rootedPartitionSum_delete (Adj : V → V → Prop) (m : Finset V → ℂ)
    (hfactor : ∀ A B, Disjoint A B → (∀ a ∈ A, ∀ b ∈ B, ¬ Adj a b) → m (A ∪ B) = m A * m B)
    (S : Finset V) (x : V) (_hx : x ∈ S) :
    rootedPartitionSum m S = rootedPartitionSum m (S.erase x) +
      ∑ C ∈ rootedClusterIndices Adj S x, m C * rootedPartitionSum m (rootedExterior Adj S C) := by
  classical
  have hno : S.powerset.filter (fun U => x ∉ U) = (S.erase x).powerset := by
    ext U
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  unfold rootedPartitionSum
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun U => x ∈ U) m, hno, add_comm]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' _ _ (fun C D => m C * m D)]
  refine Finset.sum_bij' (fun U _ => ⟨rootedPart Adj U x, U \ rootedPart Adj U x⟩)
    (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    obtain ⟨hs, hxU⟩ := Finset.mem_filter.mp hU
    have hUS := Finset.mem_powerset.mp hs
    rw [Finset.mem_sigma, Finset.mem_powerset]
    exact ⟨rootedPart_mem hUS hxU, rootedRest_subset hUS⟩
  · rintro ⟨C, D⟩ hp
    obtain ⟨hC, hD⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hCS, hxC, _⟩ := mem_rootedClusterIndices.mp hC
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset hCS ?_, Finset.mem_union_left _ hxC⟩
    exact fun y hy => (mem_rootedExterior.mp (Finset.mem_powerset.mp hD hy)).1
  · intro U _
    exact Finset.union_sdiff_of_subset (rootedPart_subset Adj U x)
  · rintro ⟨C, D⟩ hp
    obtain ⟨hC, hD⟩ := Finset.mem_sigma.mp hp
    have hDE := Finset.mem_powerset.mp hD
    dsimp only
    rw [rootedPart_union hC hDE, Finset.union_sdiff_cancel_left (disjoint_rooted_rest hDE)]
  · intro U hU
    have hUS := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    let C := rootedPart Adj U x
    have hD : U \ C ⊆ rootedExterior Adj S C := rootedRest_subset hUS
    have hf := hfactor C (U \ C) (disjoint_rooted_rest hD)
      (fun a ha y hy => (mem_rootedExterior.mp (hD hy)).2.2 a ha)
    have hCU : C ⊆ U := rootedPart_subset Adj U x
    rw [Finset.union_sdiff_of_subset hCU] at hf
    exact hf

end RootedComponents

section FiniteDeletion

variable {V ι : Type*} [DecidableEq V]
variable (Z : Finset V → ℂ) (idx : Finset V → V → Finset ι)
  (w : Finset V → V → ι → ℂ) (T : Finset V → V → ι → Finset V) (b : ℝ)
  (hb : b < 1)
  (hrec : ∀ S x, x ∈ S →
    Z S = Z (S.erase x) + ∑ i ∈ idx S x, w S x i * Z (T S x i))
  (hsub : ∀ S x, x ∈ S → ∀ i ∈ idx S x, T S x i ⊆ S.erase x)
  (hsmall : ∀ S x, x ∈ S →
    ∑ i ∈ idx S x, ‖w S x i‖ * (1 - b)⁻¹ ^ ((S.erase x) \ T S x i).card ≤ b)

include hb hrec hsub hsmall

/-- Iterating the one-vertex deletion estimate controls every restricted sum. -/
theorem finiteDeletion_subset_bound (S A : Finset V) (hA : A ⊆ S) :
    ‖Z A‖ ≤ (1 - b)⁻¹ ^ (S.card - A.card) * ‖Z S‖ := by
  have hp : 0 < 1 - b := sub_pos.mpr hb
  induction S using Finset.strongInduction generalizing A with | H S ih =>
    by_cases heq : A = S
    · subst A
      simp
    obtain ⟨x, hx, hxA⟩ := (Finset.ssubset_iff_of_subset hA).mp (ssubset_of_subset_of_ne hA heq)
    have hlt := Finset.erase_ssubset hx
    have hAe := Finset.subset_erase.mpr ⟨hA, hxA⟩
    let rem := ∑ i ∈ idx S x, w S x i * Z (T S x i)
    have hrem : ‖rem‖ ≤ b * ‖Z (S.erase x)‖ := by
      calc
        ‖rem‖ ≤ ∑ i ∈ idx S x, ‖w S x i * Z (T S x i)‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ idx S x, (‖w S x i‖ *
            (1 - b)⁻¹ ^ ((S.erase x) \ T S x i).card) * ‖Z (S.erase x)‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul, mul_assoc, Finset.card_sdiff_of_subset (hsub S x hx i hi)]
          exact mul_le_mul_of_nonneg_left (ih _ hlt _ (hsub S x hx i hi)) (norm_nonneg _)
        _ ≤ b * ‖Z (S.erase x)‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hsmall S x hx) (norm_nonneg _)
    have he : Z (S.erase x) = Z S - rem := eq_sub_of_add_eq (hrec S x hx).symm
    have htriangle : ‖Z (S.erase x)‖ ≤ ‖Z S‖ + ‖rem‖ := he ▸ norm_sub_le _ _
    have hstep : ‖Z (S.erase x)‖ ≤ (1 - b)⁻¹ * ‖Z S‖ := by
      apply (le_inv_mul_iff₀ hp).mpr
      linarith
    have hcards : S.card - A.card = ((S.erase x).card - A.card) + 1 := by
      have h₁ := Finset.card_le_card hAe
      have h₂ := Finset.card_erase_of_mem hx
      have h₃ := Finset.card_lt_card hlt
      omega
    calc
      ‖Z A‖ ≤ (1 - b)⁻¹ ^ ((S.erase x).card - A.card) * ‖Z (S.erase x)‖ :=
        ih _ hlt _ hAe
      _ ≤ (1 - b)⁻¹ ^ ((S.erase x).card - A.card) * ((1 - b)⁻¹ * ‖Z S‖) :=
        mul_le_mul_of_nonneg_left hstep (pow_nonneg (inv_nonneg.mpr hp.le) _)
      _ = _ := by rw [hcards, pow_succ, mul_assoc]

/-- Normalization at the empty set gives an exponential lower bound. -/
theorem finiteDeletion_card_lower_bound (hnorm : Z ∅ = 1) (S : Finset V) :
    (1 - b) ^ S.card ≤ ‖Z S‖ := by
  have h := finiteDeletion_subset_bound Z idx w T b hb hrec hsub hsmall S ∅ (Finset.empty_subset _)
  simp only [hnorm, norm_one, Finset.card_empty, Nat.sub_zero, inv_pow] at h
  simpa using (le_inv_mul_iff₀ (pow_pos (sub_pos.mpr hb) S.card)).mp h

end FiniteDeletion

section Animals

variable {V : Type*} [DecidableEq V]

/-- Every proper part of the animal which contains its root has an edge to its complement. -/
def IsRootedAnimal (G : SimpleGraph V) (x : V) (U : Finset V) : Prop :=
  x ∈ U ∧ ∀ A ⊆ U, x ∈ A → A ≠ U → ∃ z ∈ A, ∃ y ∈ U, y ∉ A ∧ G.Adj z y

/-- Insert an outward and a return step at a visited vertex. -/
theorem tour_extend (G : SimpleGraph V) {x z y : V} (p : G.Walk x x)
    (hz : z ∈ p.support) (hedge : G.Adj z y) :
    ∃ q : G.Walk x x, q.support.toFinset = insert y p.support.toFinset ∧
      q.length = p.length + 2 := by
  obtain ⟨l, r, rfl⟩ := p.mem_support_iff_exists_append.mp hz
  let e : G.Walk z z := .cons hedge (.cons hedge.symm .nil)
  refine ⟨l.append (e.append r), ?_, ?_⟩
  · ext v
    simp only [List.mem_toFinset, Finset.mem_insert, SimpleGraph.Walk.mem_support_append_iff]
    have hzr : v = z → v ∈ r.support := fun h => h ▸ r.start_mem_support
    simp [e]
    tauto
  · simp [e, SimpleGraph.Walk.length_append]
    omega

/-- A finite connected animal has a closed traversal using twice as many edges
as there are non-root vertices. -/
theorem rootedAnimal_tour (G : SimpleGraph V) {x : V} {U : Finset V}
    (h : IsRootedAnimal G x U) :
    ∃ p : G.Walk x x, p.support.toFinset = U ∧ p.length = 2 * (U.card - 1) := by
  suffices grow : ∀ n (A : Finset V), U.card - A.card = n → A ⊆ U → x ∈ A →
      (∃ p : G.Walk x x, p.support.toFinset = A ∧ p.length = 2 * (A.card - 1)) →
      ∃ p : G.Walk x x, p.support.toFinset = U ∧ p.length = 2 * (U.card - 1) by
    apply grow _ {x} rfl (Finset.singleton_subset_iff.mpr h.1) (by simp)
    exact ⟨.nil, by simp, by simp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hn hAU hxA hp
    by_cases hEq : A = U
    · simpa [hEq] using hp
    obtain ⟨z, hz, y, hy, hyA, hedge⟩ := h.2 A hAU hxA hEq
    obtain ⟨p, hps, hpl⟩ := hp
    have hz' : z ∈ p.support := List.mem_toFinset.mp (hps ▸ hz)
    obtain ⟨q, hqs, hql⟩ := tour_extend G p hz' hedge
    have hlt : A.card < U.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAU,hEq⟩)
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    have hcard := Finset.card_insert_of_notMem hyA
    apply ih (U.card - (insert y A).card) (by omega) (insert y A) rfl
      (Finset.insert_subset hy hAU) (Finset.mem_insert_of_mem hxA)
    exact ⟨q, by simpa [hps] using hqs, by omega⟩

/-- Supports of walks of prescribed length using a finite list of possible neighbors. -/
def walkAnimalSupports (near : V → Finset V) (x : V) : ℕ → Finset (Finset V)
  | 0 => {{x}}
  | n + 1 => (near x).biUnion fun y => (walkAnimalSupports near y n).image (insert x)

theorem card_walkAnimalSupports (near : V → Finset V) (D : ℕ)
    (hd : ∀ x, (near x).card ≤ D) (n : ℕ) (x : V) :
    (walkAnimalSupports near x n).card ≤ D ^ n := by
  induction n generalizing x with
  | zero => simp [walkAnimalSupports]
  | succ n ih =>
    calc
      _ ≤ (near x).card * D ^ n :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun y _ => Finset.card_image_le.trans (ih y))
      _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hd x)
      _ = _ := pow_succ' _ _ |>.symm

theorem walk_mem_animalSupports (G : SimpleGraph V) (near : V → Finset V)
    (hn : ∀ x y, G.Adj x y → y ∈ near x) {x z : V} (p : G.Walk x z) :
    p.support.toFinset ∈ walkAnimalSupports near x p.length := by
  induction p with
  | nil => simp [walkAnimalSupports]
  | @cons x y z h p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.toFinset_cons, SimpleGraph.Walk.length_cons,
      walkAnimalSupports, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨y, hn x y h, _, ih, rfl⟩

/-- Rooted animal count depending only on the degree bound and the animal size. -/
theorem rootedAnimal_count (G : SimpleGraph V) (near : V → Finset V)
    (hn : ∀ x y, G.Adj x y → y ∈ near x) (D : ℕ) (hd : ∀ x, (near x).card ≤ D)
    (x : V) (animals : Finset (Finset V)) (k : ℕ)
    (ha : ∀ U ∈ animals, IsRootedAnimal G x U ∧ U.card = k) :
    animals.card ≤ D ^ (2 * (k - 1)) := by
  apply le_trans (Finset.card_le_card ?_) (card_walkAnimalSupports near D hd _ x)
  intro U hU
  obtain ⟨h, hk⟩ := ha U hU
  obtain ⟨p, hps, hpl⟩ := rootedAnimal_tour G h
  simpa [hps, hpl, hk] using walk_mem_animalSupports G near hn p

/-- Sum of absolute activity majorants over animals meeting the fixed root.
The numerical bound is uniform over all finite sets of allowed animals. -/
theorem rootedAnimal_activity_sum (G : SimpleGraph V) (near : V → Finset V)
    (hn : ∀ x y, G.Adj x y → y ∈ near x) (D : ℕ) (hd : ∀ x, (near x).card ≤ D)
    (x : V) (animals : Finset (Finset V)) (ha : ∀ U ∈ animals, IsRootedAnimal G x U)
    (w : Finset V → ℝ) (a : ℝ) (ha0 : 0 ≤ a)
    (hw : ∀ U ∈ animals, w U ≤ a ^ U.card) (hsmall : (D : ℝ) ^ 2 * a < 1) :
    ∑ U ∈ animals, w U ≤ a / (1 - (D : ℝ) ^ 2 * a) := by
  let t := animals.image fun U => U.card - 1
  have hmap : ∀ U ∈ animals, U.card - 1 ∈ t :=
    fun _ h => Finset.mem_image_of_mem _ h
  let ratio := (D : ℝ) ^ 2 * a
  have hr : 0 ≤ ratio := mul_nonneg (sq_nonneg _) ha0
  rw [← Finset.sum_fiberwise_of_maps_to hmap w]
  calc
    _ ≤ ∑ j ∈ t, a * ratio ^ j := by
      apply Finset.sum_le_sum
      intro j _
      let f := animals.filter (fun U => U.card - 1 = j)
      have hsize (U) (hU : U ∈ f) : U.card = j + 1 := by
        obtain ⟨hU', hj⟩ := Finset.mem_filter.mp hU
        have hpos := Finset.card_pos.mpr (show U.Nonempty from ⟨x, (ha U hU').1⟩)
        omega
      have hc := rootedAnimal_count G near hn D hd x f (j + 1)
        (fun U hU => ⟨ha U (Finset.mem_filter.mp hU).1, hsize U hU⟩)
      have hc' : (f.card : ℝ) ≤ (D : ℝ) ^ (2 * j) := by exact_mod_cast (by simpa using hc :
        f.card ≤ D ^ (2 * j))
      calc
        _ ≤ ∑ _U ∈ f, a ^ (j+1) := Finset.sum_le_sum fun U hU => by
          simpa [hsize U hU] using hw U (Finset.mem_filter.mp hU).1
        _ = (f.card : ℝ) * a ^ (j+1) := by simp
        _ ≤ (D : ℝ) ^ (2 * j) * a ^ (j+1) :=
          mul_le_mul_of_nonneg_right hc' (pow_nonneg ha0 _)
        _ = a * ratio ^ j := by simp [ratio, pow_mul, mul_pow, pow_succ]; ring
    _ ≤ a * (1 - ratio)⁻¹ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ ha0
      simpa only [tsum_geometric_of_lt_one hr hsmall] using
        (summable_geometric_of_lt_one hr hsmall).sum_le_tsum t (fun j _ => pow_nonneg hr j)
    _ = _ := (div_eq_mul_inv _ _).symm

end Animals

section DegreeUniform

variable {V : Type*} [DecidableEq V]

/-- Root reachability implies the crossing-edge characterization of a connected animal. -/
theorem rootedCluster_isAnimal {G : SimpleGraph V} {S C : Finset V} {x : V}
    (hC : C ∈ rootedClusterIndices G.Adj S x) : IsRootedAnimal G x C := by
  obtain ⟨_, hx, hreach⟩ := mem_rootedClusterIndices.mp hC
  refine ⟨hx, ?_⟩
  intro A hAC hxA hne
  by_contra hno
  apply hne
  apply Finset.Subset.antisymm hAC
  intro y hy
  replace hy := hreach y hy
  induction hy with
  | root _ => exact hxA
  | step _ hy hed ih =>
    by_contra hnot
    exact hno ⟨_, ih, _, hy, hnot, hed⟩

/-- The deletion removes at most the cluster and the union of its neighbor lists. -/
theorem rootedExterior_removed_card (G : SimpleGraph V) (near : V → Finset V)
    (hn : ∀ a y, G.Adj a y → y ∈ near a) (D : ℕ) (hd : ∀ a, (near a).card ≤ D)
    (S C : Finset V) (x : V) : ((S.erase x) \ rootedExterior G.Adj S C).card ≤ (D + 1) * C.card := by
  classical
  have hsub : S.erase x \ rootedExterior G.Adj S C ⊆ C ∪ C.biUnion near := by
    intro y hy
    obtain ⟨hye, hyout⟩ := Finset.mem_sdiff.mp hy
    by_contra hnot
    simp only [Finset.mem_union, Finset.mem_biUnion, not_or] at hnot
    apply hyout
    exact mem_rootedExterior.mpr ⟨(Finset.mem_erase.mp hye).2, hnot.1,
      fun a ha hay => hnot.2 ⟨a, ha, hn a y hay⟩⟩
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ C.card + (C.biUnion near).card := Finset.card_union_le _ _
    _ ≤ C.card + C.card * D := Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => hd a)) _
    _ = _ := by ring

omit [DecidableEq V] in
theorem depth_le_walk {G : SimpleGraph V} (depth : V → ℕ)
    (hstep : ∀ a b, G.Adj a b → depth a ≤ depth b + 1) {u v : V} (p : G.Walk u v) :
    depth u ≤ depth v + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have he := hstep _ _ h
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- A vertex of the closed neighborhood of a rooted cluster lies within one cluster size in
any natural-valued depth function that changes by at most one along edges. -/
theorem rootedCluster_depth_le (G : SimpleGraph V) (depth : V → ℕ)
    (hstep : ∀ a b, G.Adj a b → depth a ≤ depth b + 1) {S C : Finset V} {x y : V}
    (hC : C ∈ rootedClusterIndices G.Adj S x) (hy : y ∈ C ∨ ∃ a ∈ C, G.Adj a y) :
    depth x ≤ depth y + C.card := by
  obtain ⟨p, hp, hl⟩ := rootedAnimal_tour G (rootedCluster_isAnimal hC)
  have hpos : 0 < C.card := Finset.card_pos.mpr ⟨x, (mem_rootedClusterIndices.mp hC).2.1⟩
  have hver : ∀ z ∈ C, depth x ≤ depth z + (C.card - 1) := by
    intro z hz
    have hz' : z ∈ p.support := List.mem_toFinset.mp (hp ▸ hz)
    obtain ⟨l, r, hp'⟩ := p.mem_support_iff_exists_append.mp hz'
    have h₁ := depth_le_walk depth hstep l
    have h₂ := depth_le_walk depth hstep r.reverse
    rw [SimpleGraph.Walk.length_reverse] at h₂
    rw [hp', SimpleGraph.Walk.length_append] at hl
    omega
  rcases hy with hy | ⟨a, ha, hay⟩
  · have := hver y hy
    omega
  · have := hver a ha
    have := hstep a y hay
    omega

/-- Membership in the deleted part gives the depth estimate used in boundary comparison. -/
theorem rootedCluster_removed_depth_le (G : SimpleGraph V) (depth : V → ℕ)
    (hstep : ∀ a b, G.Adj a b → depth a ≤ depth b + 1) {S C : Finset V} {x y : V}
    (hC : C ∈ rootedClusterIndices G.Adj S x) (hy : y ∈ S.erase x \ rootedExterior G.Adj S C) :
    depth x ≤ depth y + C.card := by
  classical
  obtain ⟨hye, hout⟩ := Finset.mem_sdiff.mp hy
  apply rootedCluster_depth_le G depth hstep hC
  by_contra hno
  push Not at hno
  exact hout (mem_rootedExterior.mpr ⟨(Finset.mem_erase.mp hye).2, hno.1, hno.2⟩)

/-- A degree-dependent radius for the weighted deletion estimate. -/
noncomputable def degreeClusterRadius (D : ℕ) : ℝ :=
  1 / (((D : ℝ) ^ 2 + 4) * 2 ^ (2 * (D + 1) + 1))

theorem degreeClusterRadius_pos (D : ℕ) : 0 < degreeClusterRadius D := by
  unfold degreeClusterRadius
  positivity

theorem succ_le_dyadic (k : ℕ) : 2 + k ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- The weighted deletion sum, including the spatial weight, is bounded uniformly in the
finite ambient set and in the root. -/
theorem rootedCluster_degree_smallness (G : SimpleGraph V) (near : V → Finset V)
    (hn : ∀ a y, G.Adj a y → y ∈ near a) (D : ℕ) (hd : ∀ a, (near a).card ≤ D)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ degreeClusterRadius D) (S : Finset V) (x : V) :
    2 * ∑ C ∈ rootedClusterIndices G.Adj S x,
      (let k := ((S.erase x) \ rootedExterior G.Adj S C).card
       (2 : ℝ) ^ k * ε ^ C.card * 2 ^ C.card * (2 + (k : ℝ))) ≤ 1 := by
  classical
  let E := 2 * (D + 1) + 1
  let a := (2 : ℝ) ^ E * ε
  have ha : 0 ≤ a := mul_nonneg (by positivity) hε
  have hcoeff : ((D : ℝ) ^ 2 + 4) * a ≤ 1 := by
    have hden : 0 < ((D : ℝ) ^ 2 + 4) * 2 ^ E := by positivity
    have h := (le_div_iff₀ hden).mp hsmall
    dsimp [a]
    linarith only [h]
  have hratio : (D : ℝ) ^ 2 * a < 1 := by
    rcases ha.eq_or_lt with h | h
    · rw [← h]; norm_num
    · linarith only [hcoeff, h]
  have hsum := rootedAnimal_activity_sum G near hn D hd x (rootedClusterIndices G.Adj S x)
    (fun _ hC => rootedCluster_isAnimal hC) (fun C => a ^ C.card) a ha (fun _ _ => le_rfl) hratio
  let k := fun C : Finset V => ((S.erase x) \ rootedExterior G.Adj S C).card
  have hterm (C : Finset V) :
      (2 : ℝ) ^ k C * ε ^ C.card * 2 ^ C.card * (2 + (k C : ℝ)) ≤ 2 * a ^ C.card := by
    have hk : k C ≤ (D + 1) * C.card := rootedExterior_removed_card G near hn D hd S C x
    have hpow : 2 + (k C : ℝ) ≤ (2 : ℝ) ^ (k C + 1) := by exact_mod_cast succ_le_dyadic (k C)
    have hexp : k C + C.card + (k C + 1) ≤ E * C.card + 1 := by
      dsimp [E]
      nlinarith only [hk]
    calc
      _ ≤ (2 : ℝ) ^ k C * ε ^ C.card * 2 ^ C.card * 2 ^ (k C + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 ^ (k C + C.card + (k C + 1)) * ε ^ C.card := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (E * C.card + 1) * ε ^ C.card := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hexp) (pow_nonneg hε _)
      _ = _ := by rw [pow_succ, pow_mul]; dsimp [a]; rw [mul_pow]; ring
  calc
    _ ≤ 2 * ∑ C ∈ rootedClusterIndices G.Adj S x, 2 * a ^ C.card := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum (fun C _ => hterm C)
    _ = 4 * ∑ C ∈ rootedClusterIndices G.Adj S x, a ^ C.card := by rw [← Finset.mul_sum]; ring
    _ ≤ 4 * (a / (1 - (D : ℝ) ^ 2 * a)) := by linarith only [hsum]
    _ ≤ 1 := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hratio)]
      linarith only [hcoeff]

end DegreeUniform

section LocalSystems

universe u v w

/-- Bounded measurable perturbations of the unit weight on a finite product of
probability spaces. The factors in the partition function are `1 + perturbation`. -/
structure LocalProductSystem (V : Type u) where
  Coord : Type v
  [coordFintype : Fintype Coord]
  [coordDecidableEq : DecidableEq Coord]
  State : Coord → Type w
  [stateMeasurable : ∀ j, MeasurableSpace (State j)]
  reference : (j : Coord) → MeasureTheory.Measure (State j)
  [probability : ∀ j, MeasureTheory.IsProbabilityMeasure (reference j)]
  support : V → Finset Coord
  perturbation : (i : V) → ((j : support i) → State j) → ℂ
  measurable : ∀ i, Measurable (perturbation i)
  bound : V → ℝ
  norm_le : ∀ i a, ‖perturbation i a‖ ≤ bound i

attribute [local instance] LocalProductSystem.coordFintype LocalProductSystem.coordDecidableEq
  LocalProductSystem.stateMeasurable LocalProductSystem.probability

namespace LocalProductSystem

open MeasureTheory

variable {V : Type u} (M : LocalProductSystem V)

/-- Evaluate a local perturbation on the full product. -/
def eval (i : V) (x : ∀ j, M.State j) : ℂ := M.perturbation i (fun j => x j)

theorem measurable_eval (i : V) : Measurable (M.eval i) :=
  (M.measurable i).comp (Measurable.of_eval fun _ => measurable_pi_apply _)

/-- Partition function of a finite family of factors. -/
noncomputable def partition (S : Finset V) : ℂ :=
  ∫ x, ∏ i ∈ S, (1 + M.eval i x) ∂Measure.pi M.reference

/-- Integrated product of perturbations indexed by a subset. -/
noncomputable def moment (A : Finset V) : ℂ :=
  subsetMoment (Measure.pi M.reference) M.eval A

theorem partition_expansion (S : Finset V) :
    M.partition S = ∑ A ∈ S.powerset, M.moment A :=
  integral_prod_one_add_eq_sum_subsetMoment _ S _ (fun i _ => M.measurable_eval i)
    M.bound (fun i _ _ => M.norm_le i _)

theorem moment_bound (A : Finset V) :
    ‖M.moment A‖ ≤ ∏ i ∈ A, M.bound i :=
  subsetMoment_norm_le _ _ A M.bound (fun i _ _ => M.norm_le i _)

@[simp] theorem partition_empty : M.partition ∅ = 1 := by
  simp [partition]

variable [DecidableEq V]

/-- The dependency graph must contain every overlap between distinct labels. -/
def Covers (adj : V → V → Prop) : Prop :=
  ∀ i j, i ≠ j → ¬ Disjoint (M.support i) (M.support j) → adj i j

theorem moment_factor {adj : V → V → Prop} (hc : M.Covers adj) (A B : Finset V)
    (hd : Disjoint A B) (hs : ∀ a ∈ A, ∀ b ∈ B, ¬ adj a b) :
    M.moment (A ∪ B) = M.moment A * M.moment B := by
  apply subsetMoment_union_of_disjoint_coordinates M.reference A B M.support M.perturbation
    M.measurable hd
  rw [Finset.disjoint_biUnion_left]
  intro a ha
  rw [Finset.disjoint_biUnion_right]
  intro b hb
  by_contra hn
  exact hs a ha b hb (hc a b (fun e => Finset.disjoint_left.mp hd ha (e ▸ hb)) hn)

end LocalProductSystem
end LocalSystems

section LocalRecursion

open MeasureTheory

namespace LocalProductSystem

attribute [local instance] coordFintype coordDecidableEq stateMeasurable probability

variable {V : Type*} (M : LocalProductSystem V)

theorem moment_le_pow {ε : ℝ} (hu : ∀ i, M.bound i ≤ ε) (C : Finset V) :
    ‖M.moment C‖ ≤ ε ^ C.card := by
  simpa [moment] using subsetMoment_norm_le (MeasureTheory.Measure.pi M.reference)
    M.eval C (fun _ => ε) (fun i _ _ => (M.norm_le i _).trans (hu i))

variable [DecidableEq V] {adj : V → V → Prop}

/-- Exact recursion for the product integral with overlapping interaction supports. -/
theorem partition_delete (hc : M.Covers adj) (S : Finset V) (x : V) (hx : x ∈ S) :
    M.partition S = M.partition (S.erase x) + ∑ C ∈ rootedClusterIndices adj S x,
      M.moment C * M.partition (rootedExterior adj S C) := by
  simpa only [M.partition_expansion, rootedPartitionSum] using
    rootedPartitionSum_delete adj M.moment (M.moment_factor hc) S x hx

/-- Number of other factors removed with the rooted connected component. -/
noncomputable def deletedCount (adj : V → V → Prop) (S : Finset V) (x : V) (C : Finset V) : ℕ :=
  ((S.erase x) \ rootedExterior adj S C).card

/-- Under the hypotheses on small perturbations, the weighted rooted sum, nonzero partitions and
inverse ratios, the forward ratio is within one half of one. -/
theorem partition_step_near_one (hc : M.Covers adj) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, M.bound i ≤ ε)
    (hs : ∀ S x, x ∈ S → ∑ C ∈ rootedClusterIndices adj S x,
      (2:ℝ) ^ deletedCount adj S x C * ε ^ C.card ≤ 1 / 2)
    (hn : ∀ S, M.partition S ≠ 0)
    (hr : ∀ S A, A ⊆ S → ‖M.partition A / M.partition S‖ ≤ (2:ℝ) ^ (S \ A).card)
    (S : Finset V) (x : V) (hx : x ∈ S) :
    ‖M.partition S / M.partition (S.erase x) - 1‖ ≤ 1/2 := by
  let E := S.erase x
  have he : M.partition S / M.partition E = 1 + ∑ C ∈ rootedClusterIndices adj S x,
      M.moment C * (M.partition (rootedExterior adj S C) / M.partition E) := by
    conv_lhs => rw [M.partition_delete hc S x hx, add_div, div_self (hn E), Finset.sum_div]
    simp only [mul_div_assoc]
  have hsum : ‖∑ C ∈ rootedClusterIndices adj S x,
      M.moment C * (M.partition (rootedExterior adj S C) / M.partition E)‖ ≤ 1/2 := by
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun C hC => ?_) (hs S x hx))
    rw [norm_mul, mul_comm ((2:ℝ)^_) (ε^_)]
    exact mul_le_mul (M.moment_le_pow hu C) (hr E _ (rootedExterior_subset_erase adj S x C hC)) (norm_nonneg _) (pow_nonneg hε _)
  rw [he, add_sub_cancel_left]
  exact hsum

/-- A common perturbation bound and a weighted rooted sum imply zero-freeness
for each finite volume. The lower bound can decay with the number of factors. -/
theorem partition_bounds (hc : M.Covers adj) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, M.bound i ≤ ε)
    (hs : ∀ S x, x ∈ S → ∑ C ∈ rootedClusterIndices adj S x,
      (2:ℝ) ^ deletedCount adj S x C * ε ^ C.card ≤ 1 / 2) :
    (∀ S, (1/2 : ℝ) ^ S.card ≤ ‖M.partition S‖) ∧
    (∀ S, M.partition S ≠ 0) ∧
    (∀ S A, A ⊆ S → ‖M.partition A / M.partition S‖ ≤ (2:ℝ) ^ (S \ A).card) ∧
    (∀ S x, x ∈ S → ‖M.partition S / M.partition (S.erase x)‖ ≤ 3 / 2) := by
  have hmoment := M.moment_le_pow hu
  have hsmall : ∀ S x, x ∈ S → ∑ C ∈ rootedClusterIndices adj S x,
      ‖M.moment C‖ * (1-(1/2:ℝ))⁻¹ ^ ((S.erase x) \ rootedExterior adj S C).card ≤ 1/2 := by
    intro S x hx
    refine le_trans (Finset.sum_le_sum fun C _ => ?_) (hs S x hx)
    norm_num [deletedCount, mul_comm _ (ε ^ _)]
    exact hmoment C
  have sub (S : Finset V) (x : V) (_ : x ∈ S) := rootedExterior_subset_erase adj S x
  have lower := finiteDeletion_card_lower_bound M.partition _ _ _ _ (by norm_num)
    (M.partition_delete hc) sub hsmall M.partition_empty
  norm_num at lower
  have hn (S : Finset V) := norm_pos_iff.mp ((pow_pos (by norm_num : (0:ℝ)<1/2) S.card).trans_le (lower S))
  have hr (S A : Finset V) (ha : A ⊆ S) : ‖M.partition A / M.partition S‖ ≤ (2:ℝ)^(S \ A).card := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hn S)), Finset.card_sdiff_of_subset ha]
    have h := finiteDeletion_subset_bound M.partition _ _ _ _ (by norm_num)
      (M.partition_delete hc) sub hsmall S A ha
    norm_num at h
    exact h
  refine ⟨lower, hn, hr, ?_⟩
  intro S x hx
  have hstep := M.partition_step_near_one hc hε hu hs hn hr S x hx
  have ht := norm_add_le (M.partition S / M.partition (S.erase x) - 1) 1
  rw [sub_add_cancel, norm_one] at ht
  linarith

end LocalProductSystem
end LocalRecursion

section BoundaryComparison

variable {V ι : Type*} [DecidableEq V]

/-- Comparison of finite deletion recursions with common residual sets. The function
`f` bounds the change in each normalized deletion, relative to its norm bound `L`.
The inequality on `f` involves only activities and residual sets. -/
theorem finiteDeletion_comparison
    (Z Y : Finset V → ℂ) (idx : Finset V → V → Finset ι)
    (w v : Finset V → V → ι → ℂ) (T : Finset V → V → ι → Finset V)
    (L : ℝ) (hL : 0 ≤ L) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hz : ∀ S, Z S ≠ 0) (hy : ∀ S, Y S ≠ 0)
    (hzrec : ∀ S x, x ∈ S → Z S = Z (S.erase x) + ∑ i ∈ idx S x, w S x i * Z (T S x i))
    (hyrec : ∀ S x, x ∈ S → Y S = Y (S.erase x) + ∑ i ∈ idx S x, v S x i * Y (T S x i))
    (hsub : ∀ S x, x ∈ S → ∀ i ∈ idx S x, T S x i ⊆ S.erase x)
    (hzbound : ∀ S A, A ⊆ S → ‖Z A / Z S‖ ≤ L ^ (S \ A).card)
    (hybound : ∀ S A, A ⊆ S → ‖Y A / Y S‖ ≤ L ^ (S \ A).card)
    (hlocal : ∀ S x, x ∈ S →
      L * ∑ i ∈ idx S x, L ^ ((S.erase x) \ T S x i).card *
        (‖w S x i - v S x i‖ + ‖v S x i‖ * ∑ y ∈ (S.erase x) \ T S x i, f y) ≤ f x)
    (S A : Finset V) (hA : A ⊆ S) :
    ‖Z A / Z S - Y A / Y S‖ ≤ L ^ (S \ A).card * ∑ y ∈ S \ A, f y := by
  classical
  induction S using Finset.strongInduction generalizing A with | H S ih =>
    by_cases heq : A = S
    · subst A
      simp [hz, hy]
    obtain ⟨x, hx, hxA⟩ := (Finset.ssubset_iff_of_subset hA).mp (ssubset_of_subset_of_ne hA heq)
    let E := S.erase x
    have hE : E ⊂ S := Finset.erase_ssubset hx
    have hAE : A ⊆ E := Finset.subset_erase.mpr ⟨hA, hxA⟩
    have hsingleton : S \ E = {x} := by ext y; by_cases h : y = x <;> simp_all [E]
    have hLZ : ‖Z E / Z S‖ ≤ L := by simpa [hsingleton] using hzbound S E hE.le
    have hLY : ‖Y E / Y S‖ ≤ L := by simpa [hsingleton] using hybound S E hE.le
    let B := ∑ i ∈ idx S x, L ^ (E \ T S x i).card *
        (‖w S x i - v S x i‖ + ‖v S x i‖ * ∑ y ∈ E \ T S x i, f y)
    have hsum : ‖Z S / Z E - Y S / Y E‖ ≤ B := by
      have expand (P : Finset V → ℂ) (a : ι → ℂ) (hn : P E ≠ 0)
          (hr : P S = P E + ∑ i ∈ idx S x, a i * P (T S x i)) :
          P S / P E = 1 + ∑ i ∈ idx S x, a i * (P (T S x i) / P E) := by
        conv_lhs => rw [hr, add_div, div_self hn, Finset.sum_div]
        simp only [mul_div_assoc]
      rw [expand Z _ (hz E) (hzrec S x hx), expand Y _ (hy E) (hyrec S x hx),
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      let U := T S x i
      have hU : U ⊆ E := hsub S x hx i hi
      have hid : w S x i * (Z U / Z E) - v S x i * (Y U / Y E) =
          (w S x i - v S x i) * (Z U / Z E) + v S x i * (Z U / Z E - Y U / Y E) := by ring
      rw [show T S x i = U from rfl, hid]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc
        _ ≤ ‖w S x i - v S x i‖ * L ^ (E \ U).card +
            ‖v S x i‖ * (L ^ (E \ U).card * ∑ y ∈ E \ U, f y) :=
          add_le_add (mul_le_mul_of_nonneg_left (hzbound E U hU) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (ih E hE U hU) (norm_nonneg _))
        _ = _ := by ring
    have hstep : ‖Z E / Z S - Y E / Y S‖ ≤ L * f x := by
      have hid : Z E / Z S - Y E / Y S =
          -((Z E / Z S) * (Y E / Y S) * (Z S / Z E - Y S / Y E)) := by
        field_simp [hz, hy]
        ring
      rw [hid, norm_neg, norm_mul, norm_mul]
      calc
        _ ≤ (L * L) * B := mul_le_mul
          (mul_le_mul hLZ hLY (norm_nonneg _) hL) hsum (norm_nonneg _) (mul_nonneg hL hL)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlocal S x hx) hL
    have hparts : S \ A = insert x (E \ A) := by
      ext y
      by_cases h : y = x <;> simp_all [E]
    have hnot : x ∉ E \ A := by simp [E]
    have hid : Z A / Z S - Y A / Y S =
        (Z A / Z E - Y A / Y E) * (Z E / Z S) + (Y A / Y E) * (Z E / Z S - Y E / Y S) := by
      field_simp [hz, hy]
      ring
    rw [hid, hparts, Finset.card_insert_of_notMem hnot, Finset.sum_insert hnot, pow_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (L ^ (E \ A).card * ∑ y ∈ E \ A, f y) * L +
          L ^ (E \ A).card * (L * f x) :=
        add_le_add (mul_le_mul (ih E hE A hAE) hLZ (norm_nonneg _)
            (mul_nonneg (pow_nonneg hL _) (Finset.sum_nonneg fun y _ => hf y)))
          (mul_le_mul (hybound E A hAE) hstep (norm_nonneg _) (pow_nonneg hL _))
      _ = _ := by ring

end BoundaryComparison

section BoundaryDepth

namespace LocalProductSystem

variable {V : Type*} [DecidableEq V] (M P : LocalProductSystem V) {adj : V → V → Prop}

/-- Weighted smallness used for comparing boundary data. Only the graph and the
common norm bound enter. -/
def BoundarySmall (adj : V → V → Prop) (ε : ℝ) : Prop :=
  ∀ (S : Finset V) (x : V), x ∈ S →
    2 * ∑ C ∈ rootedClusterIndices adj S x,
      (2:ℝ) ^ deletedCount adj S x C * ε ^ C.card * 2 ^ C.card *
        (2 + (deletedCount adj S x C : ℝ)) ≤ 1

theorem BoundarySmall.partition_small {ε : ℝ} (hε : 0 ≤ ε) (hs : BoundarySmall adj ε)
    (S : Finset V) (x : V) (hx : x ∈ S) :
    ∑ C ∈ rootedClusterIndices adj S x, (2:ℝ)^deletedCount adj S x C * ε^C.card ≤ 1/2 := by
  have h := hs S x hx
  have hh : ∑ C ∈ rootedClusterIndices adj S x, (2:ℝ)^deletedCount adj S x C * ε^C.card ≤
      ∑ C ∈ rootedClusterIndices adj S x, (2:ℝ)^deletedCount adj S x C * ε^C.card *
        2^C.card * (2 + (deletedCount adj S x C : ℝ)) := by
    refine Finset.sum_le_sum fun C _ => ?_
    have h₁ : (1:ℝ) ≤ 2 ^ C.card := one_le_pow₀ (by norm_num)
    have h₂ : (1:ℝ) ≤ 2 + (deletedCount adj S x C : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (deletedCount adj S x C)]
    exact (le_mul_of_one_le_right (by positivity) h₁).trans
      (le_mul_of_one_le_right (by positivity) h₂)
  linarith

omit [DecidableEq V] in
theorem depth_scale {r s k : ℕ} (hrs : r ≤ s+k) :
    (1/2:ℝ)^s ≤ 2^k * (1/2:ℝ)^r := by
  rw [one_div, inv_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  simpa only [← pow_add] using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hrs)

/-- Under the weighted smallness condition and the cluster-depth bound, agreement of positive-
depth moments gives exponential decay of the inverse-ratio difference. -/
theorem inverseRatio_boundary_decay {ε : ℝ} (hε : 0 ≤ ε)
    (hM : M.Covers adj) (hP : P.Covers adj)
    (hu : ∀ i, M.bound i ≤ ε) (hv : ∀ i, P.bound i ≤ ε)
    (hs : BoundarySmall adj ε) (depth : V → ℕ)
    (hdepth : ∀ S x C, C ∈ rootedClusterIndices adj S x →
      ∀ y, y ∈ C ∨ (∃ z ∈ C, adj z y) → depth x ≤ depth y + C.card)
    (hagree : ∀ C, (∀ y ∈ C, 0 < depth y) → M.moment C = P.moment C)
    (S : Finset V) (x : V) (hx : x ∈ S) :
    ‖M.partition (S.erase x) / M.partition S - P.partition (S.erase x) / P.partition S‖ ≤
      2 * (1/2:ℝ)^(depth x) := by
  classical
  let f := fun y => (1/2:ℝ)^(depth y)
  have fpos (y : V) : 0 ≤ f y := pow_nonneg (by norm_num) _
  have hlocal (U : Finset V) (a : V) (ha : a ∈ U) :
      2 * ∑ C ∈ rootedClusterIndices adj U a,
        (2:ℝ)^deletedCount adj U a C * (‖M.moment C - P.moment C‖ +
          ‖P.moment C‖ * ∑ y ∈ (U.erase a) \ rootedExterior adj U C, f y) ≤ f a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs U a ha) (fpos a) |>.trans_eq (one_mul _))
    rw [mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro C hC
    let W := (U.erase a) \ rootedExterior adj U C
    let p : ℝ := 2 ^ C.card * f a
    have hp : 0 ≤ p := mul_nonneg (by positivity) (fpos a)
    have hfwards (y : V) (hy : y ∈ C ∨ ∃ z ∈ C, adj z y) : f y ≤ p :=
      depth_scale (hdepth U a C hC y hy)
    have hdiff : ‖M.moment C - P.moment C‖ ≤ 2 * ε ^ C.card * p := by
      by_cases hal : ∀ y ∈ C, 0 < depth y
      · rw [hagree C hal, sub_self, norm_zero]
        positivity
      · push Not at hal
        obtain ⟨y, hy, hy0⟩ := hal
        have h1 : 1 ≤ p := by simpa [f, show depth y = 0 by omega] using hfwards y (.inl hy)
        calc
          _ ≤ ‖M.moment C‖ + ‖P.moment C‖ := norm_sub_le _ _
          _ ≤ 2 * ε ^ C.card := by linarith [M.moment_le_pow hu C, P.moment_le_pow hv C]
          _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
    have hsum : ∑ y ∈ W, f y ≤ (W.card : ℝ) * p := by
      calc
        _ ≤ ∑ _y ∈ W, p := by
          apply Finset.sum_le_sum
          intro y hy
          obtain ⟨hyU, hyE⟩ := Finset.mem_sdiff.mp hy
          apply hfwards
          by_contra! h
          exact hyE (mem_rootedExterior.mpr ⟨Finset.mem_of_mem_erase hyU, h.1, h.2⟩)
        _ = _ := by simp
    have hterm := add_le_add hdiff (mul_le_mul (P.moment_le_pow hv C) hsum
      (Finset.sum_nonneg fun y _ => fpos y) (pow_nonneg hε _))
    calc
      _ ≤ (2:ℝ)^deletedCount adj U a C * (2 * ε^C.card * p + ε^C.card * (W.card*p)) :=
        mul_le_mul_of_nonneg_left hterm (by positivity)
      _ = (2:ℝ)^deletedCount adj U a C * ε^C.card * 2^C.card *
          (2 + (deletedCount adj U a C : ℝ)) * f a := by
        unfold p
        change _ = _ * _ * _ * (2 + (W.card : ℝ)) * _
        ring
  obtain ⟨_, hz, hzB, _⟩ := M.partition_bounds hM hε hu (hs.partition_small hε)
  obtain ⟨_, hy, hyB, _⟩ := P.partition_bounds hP hε hv (hs.partition_small hε)
  have H := finiteDeletion_comparison M.partition P.partition (rootedClusterIndices adj)
    (fun _ _ => M.moment) (fun _ _ => P.moment) (fun U _ => rootedExterior adj U)
    2 (by norm_num) f fpos hz hy (M.partition_delete hM) (P.partition_delete hP)
    (fun U a _ => rootedExterior_subset_erase adj U a) hzB hyB hlocal S (S.erase x) (Finset.erase_subset _ _)
  have he : S \ S.erase x = {x} := by ext y; by_cases e : y=x <;> simp_all
  simpa [he, f] using H

end LocalProductSystem
end BoundaryDepth

section MarkedInsertions

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The finite integral with one factor for each selected label. -/
noncomputable def finiteProductPartition (μ : Measure Ω) (φ : ι → Ω → ℂ) (S : Finset ι) : ℂ :=
  ∫ u, ∏ i ∈ S, (1 + φ i u) ∂μ

/-- The normalized insertion of an observable in the finite product integral. -/
noncomputable def markedExpectation (μ : Measure Ω) (φ : ι → Ω → ℂ) (S : Finset ι)
    (F : Ω → ℂ) : ℂ :=
  (∫ u, F u * ∏ i ∈ S, (1 + φ i u) ∂μ) / finiteProductPartition μ φ S

/-- Insertion of a separate marked factor computes the normalized observable. -/
theorem finiteProductPartition_insert_div [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : ι → Ω → ℂ) (S : Finset ι) (x : ι) (hx : x ∉ S) (t : ℂ) (F : Ω → ℂ)
    (hmarker : ∀ u, φ x u = t * F u)
    (hm : ∀ i ∈ S, Measurable (φ i)) (b : ι → ℝ) (hb : ∀ i ∈ S, ∀ u, ‖φ i u‖ ≤ b i)
    (hF : Measurable F) (M : ℝ) (hM : ∀ u, ‖F u‖ ≤ M)
    (hZ : finiteProductPartition μ φ S ≠ 0) :
    finiteProductPartition μ φ (insert x S) / finiteProductPartition μ φ S =
      1 + t * markedExpectation μ φ S F := by
  let w := fun u ↦ ∏ i ∈ S, (1 + φ i u)
  have hw : Integrable w μ := by
    refine ⟨(S.measurable_prod (fun i hi ↦ measurable_const.add (hm i hi))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C := ∏ i ∈ S, (1 + b i)) (Eventually.of_forall ?_)⟩
    intro u
    dsimp [w]
    rw [Complex.norm_prod]
    apply Finset.prod_le_prod₀ (fun i hi ↦ norm_nonneg _)
    intro i hi
    exact (norm_add_le (1 : ℂ) (φ i u)).trans
      (add_le_add (by simp) (hb i hi u))
  have hFw := hw.bdd_mul hF.aestronglyMeasurable (Eventually.of_forall hM)
  have hsplit : finiteProductPartition μ φ (insert x S) =
      finiteProductPartition μ φ S + t * ∫ u, F u * w u ∂μ := by
    unfold finiteProductPartition
    simp_rw [Finset.prod_insert hx, hmarker, add_mul, one_mul, mul_assoc]
    rw [integral_add hw (hFw.const_mul t), integral_const_mul]
  rw [hsplit, markedExpectation, add_div, div_self hZ, mul_div_assoc]

/-- A bound on the two forward ratios transfers an inverse-ratio difference to the insertion. -/
theorem markedExpectation_sub_le_of_inverse_ratios {E₁ E₂ r₁ r₂ t : ℂ} {B₁ B₂ : ℝ}
    (ht : t ≠ 0) (h₁ : r₁ = 1 + t * E₁) (h₂ : r₂ = 1 + t * E₂)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (hb₁ : ‖r₁‖ ≤ B₁) (hb₂ : ‖r₂‖ ≤ B₂) :
    ‖E₁ - E₂‖ ≤ (B₁ * B₂ / ‖t‖) * ‖r₁⁻¹ - r₂⁻¹‖ := by
  have h : E₁ - E₂ = (r₁ * r₂ / t) * (r₂⁻¹ - r₁⁻¹) := by
    field_simp [ht, hr₁, hr₂]
    rw [h₁, h₂]
    ring
  rw [h, norm_mul, norm_div, norm_mul, norm_sub_rev r₂⁻¹]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul hb₁ hb₂ (norm_nonneg _) ((norm_nonneg _).trans hb₁))
      (norm_nonneg _)) (norm_nonneg _)

/-- A common upper bound on the forward ratios transfers the Cauchy property to the observables. -/
theorem markedExpectation_tendsto_of_inverse_ratios {E r : ℕ → ℂ} {t : ℂ} {B : ℝ}
    (ht : t ≠ 0) (h : ∀ n, r n = 1 + t * E n) (hr : ∀ n, r n ≠ 0)
    (hb : ∀ n, ‖r n‖ ≤ B) (hc : CauchySeq (fun n ↦ (r n)⁻¹)) :
    ∃ L, Tendsto E atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  obtain ⟨b, _, hbound, hlim⟩ := cauchySeq_iff_le_tendsto_0.mp hc
  let K := B * B / ‖t‖
  have hK : 0 ≤ K := div_nonneg (mul_self_nonneg B) (norm_nonneg _)
  apply cauchySeq_of_le_tendsto_0 (fun N ↦ K * b N)
  · intro n m N hn hm
    rw [dist_eq_norm]
    apply (markedExpectation_sub_le_of_inverse_ratios ht (h n) (h m)
      (hr n) (hr m) (hb n) (hb m)).trans
    apply mul_le_mul_of_nonneg_left _ hK
    simpa only [dist_eq_norm] using hbound n m N hn hm
  · simpa using hlim.const_mul K

/-- A geometric comparison across a family of boundary choices gives one limit for every choice. -/
theorem markedExpectation_common_limit_of_geometric {σ : Type*} (s₀ : σ)
    {E r : σ → ℕ → ℂ} {t : ℂ} {B C q : ℝ} (ht : t ≠ 0) (hq₀ : 0 ≤ q) (hq : q < 1)
    (h : ∀ s n, r s n = 1 + t * E s n) (hr : ∀ s n, r s n ≠ 0)
    (hb : ∀ s n, ‖r s n‖ ≤ B)
    (hclose : ∀ a b n m N, N ≤ n → N ≤ m →
      ‖(r a n)⁻¹ - (r b m)⁻¹‖ ≤ C * q ^ N) :
    ∃ L, ∀ s, Tendsto (E s) atTop (𝓝 L) := by
  have hlim : Tendsto (fun n : ℕ ↦ C * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq).const_mul C
  have hc : CauchySeq (fun n ↦ (r s₀ n)⁻¹) :=
    cauchySeq_of_le_tendsto_0 _ (fun n m N hn hm ↦ by
      simpa only [dist_eq_norm] using hclose s₀ s₀ n m N hn hm) hlim
  obtain ⟨L, hL⟩ := markedExpectation_tendsto_of_inverse_ratios ht (h s₀) (hr s₀) (hb s₀) hc
  refine ⟨L, fun s ↦ ?_⟩
  let K := B * B / ‖t‖
  have hK : 0 ≤ K := div_nonneg (mul_self_nonneg B) (norm_nonneg _)
  have hd : Tendsto (fun n ↦ E s n - E s₀ n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ (markedExpectation_sub_le_of_inverse_ratios ht (h s n) (h s₀ n)
        (hr s n) (hr s₀ n) (hb s n) (hb s₀ n)).trans
          (mul_le_mul_of_nonneg_left (hclose s s₀ n n n le_rfl le_rfl) hK))
    simpa using hlim.const_mul K
  simpa using hd.add hL

end MarkedInsertions


section InnerCoordinates

/-- Two finite boxes in the same ambient coordinate set agree on moments whose
factors have the same formula on a common inner box. The ambient set may be infinite. -/
theorem integral_prod_eq_of_inner_box
    {I α : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {J B D : Finset I} (hB : J ⊆ B) (hD : J ⊆ D) (A : Finset α)
    (fB : α → ((i : B) → X i) → ℂ) (fD : α → ((i : D) → X i) → ℂ)
    (g : α → ((i : J) → X i) → ℂ) (hg : ∀ a ∈ A, Measurable (g a))
    (hfB : ∀ a ∈ A, ∀ u, fB a u = g a (Finset.restrict₂ hB u))
    (hfD : ∀ a ∈ A, ∀ u, fD a u = g a (Finset.restrict₂ hD u)) :
    (∫ u, ∏ a ∈ A, fB a u ∂Measure.pi (fun i : B ↦ μ i)) =
      ∫ u, ∏ a ∈ A, fD a u ∂Measure.pi (fun i : D ↦ μ i) := by
  let G := fun u ↦ ∏ a ∈ A, g a u
  have hG : Measurable G := A.measurable_prod hg
  have hrestrict (T : Finset I) (h : J ⊆ T) :
      (∫ u, G (Finset.restrict₂ h u) ∂Measure.pi (fun i : T ↦ μ i)) =
      ∫ v, G v ∂Measure.pi (fun i : J ↦ μ i) := by
    exact (integral_map (Finset.measurable_restrict₂ h).aemeasurable
      hG.aestronglyMeasurable).symm.trans
      (congrArg (fun m ↦ ∫ v, G v ∂m) (isProjectiveMeasureFamily_pi μ T J h).symm)
  have hleft (u) : ∏ a ∈ A, fB a u = G (Finset.restrict₂ hB u) :=
    Finset.prod_congr rfl (fun a ha ↦ hfB a ha u)
  have hright (u) : ∏ a ∈ A, fD a u = G (Finset.restrict₂ hD u) :=
    Finset.prod_congr rfl (fun a ha ↦ hfD a ha u)
  simp_rw [hleft, hright]
  exact (hrestrict B hB).trans (hrestrict D hD).symm

end InnerCoordinates


section Geometry

/-- Integer sites of a finite-dimensional cubic lattice. -/
abbrev CubeSite (d : ℕ) := Fin d → ℤ

def InCenteredCube {d : ℕ} (n : ℕ) (u : CubeSite d) : Prop :=
  ∀ i, -(n : ℤ) ≤ u i ∧ u i ≤ (n : ℤ)

/-- Centered representatives of the torus of odd side length (2n+1). -/
def wrapCubeSite {d : ℕ} (n : ℕ) (u : CubeSite d) : CubeSite d :=
  fun i => (u i + (n : ℤ)) % (2 * (n : ℤ) + 1) - (n : ℤ)

theorem wrapCubeSite_mem {d : ℕ} (n : ℕ) (u : CubeSite d) :
    InCenteredCube n (wrapCubeSite n u) := by
  intro i
  have hl : 0 < 2 * (n : ℤ) + 1 := by omega
  have h₀ := Int.emod_nonneg (u i + (n : ℤ)) (ne_of_gt hl)
  have h₁ := Int.emod_lt_of_pos (u i + (n : ℤ)) hl
  simp only [wrapCubeSite]
  omega

theorem wrapCubeSite_of_mem {d : ℕ} {n : ℕ} {u : CubeSite d} (h : InCenteredCube n u) :
    wrapCubeSite n u = u := by
  funext i
  obtain ⟨hl, hr⟩ := h i
  simp only [wrapCubeSite, Int.emod_eq_of_lt (by omega : 0 ≤ u i + (n : ℤ))
    (by omega : u i + (n : ℤ) < 2 * (n : ℤ) + 1)]
  omega

/-- Recover the anchor of a second periodic factor from a shared translated site. -/
theorem wrapped_neighbor_center {d : ℕ} {n : ℕ} (x u y v : CubeSite d)
    (hy : InCenteredCube n y) (h : wrapCubeSite n (x + u) = wrapCubeSite n (y + v)) :
    wrapCubeSite n (x + u - v) = y := by
  refine Eq.trans ?_ (wrapCubeSite_of_mem hy)
  funext i
  have he := congrFun h i
  simp only [wrapCubeSite, Pi.add_apply] at he
  have hc : Int.ModEq (2 * (n : ℤ) + 1) (x i + u i + (n : ℤ)) (y i + v i + (n : ℤ)) := by
    unfold Int.ModEq
    omega
  have hc' := hc.sub_right (v i)
  rw [show y i + v i + (n : ℤ) - v i = y i + (n : ℤ) by ring,
    show x i + u i + (n : ℤ) - v i = x i + u i - v i + (n : ℤ) by ring] at hc'
  exact congrArg (· - (n : ℤ)) hc'

inductive CubeBoundary
  | fixedExterior | openBoundary | periodic
  deriving DecidableEq

/-- Unoccupied factors are represented by zero in the Mayer expansion. -/
noncomputable def cubeMayerFactor {d : ℕ} {I X : Type*}
    (mode : CubeBoundary) (n : ℕ) (x : CubeSite d) (offset : I → CubeSite d)
    (f : (I → X) → ℂ) (field exterior : CubeSite d → X) : ℂ := by
  classical
  exact match mode with
  | .fixedExterior => f (fun i => if InCenteredCube n (x + offset i)
      then field (x + offset i) else exterior (x + offset i))
  | .openBoundary => if ∀ i, InCenteredCube n (x + offset i) then
      f (fun i => field (x + offset i)) else 0
  | .periodic => f (fun i => field (wrapCubeSite n (x + offset i)))

/-- The three prescriptions evaluate the same factor whenever every slot is interior. -/
theorem cubeMayerFactor_interior {d : ℕ} {I X : Type*}
    (mode : CubeBoundary) (n : ℕ) (x : CubeSite d) (offset : I → CubeSite d)
    (f : (I → X) → ℂ) (field exterior : CubeSite d → X)
    (h : ∀ i, InCenteredCube n (x + offset i)) :
    cubeMayerFactor mode n x offset f field exterior = f (fun i => field (x + offset i)) := by
  cases mode <;> simp [cubeMayerFactor, h, fun i => wrapCubeSite_of_mem (h i)]

def centerRepresentative {d : ℕ} (mode : CubeBoundary) (n : ℕ) (u : CubeSite d) :
    CubeSite d := match mode with
  | .periodic => wrapCubeSite n u
  | _ => u

variable {d : ℕ} {K I : Type*} [Fintype K] [Fintype I] [DecidableEq K]

/-- Possible neighbors, indexed by a slot of the first factor, the species of the
second factor and its shared slot. Repeated slots only decrease the count. -/
noncomputable def cubeNeighbors (mode : CubeBoundary) (n : ℕ) (offset : K → I → CubeSite d)
    (u : CubeSite d × K) : Finset (CubeSite d × K) := by
  classical
  exact Finset.univ.image (fun p : I × K × I =>
    (centerRepresentative mode n (u.1 + offset u.2 p.1 - offset p.2.1 p.2.2), p.2.1))

theorem cubeNeighbors_card (mode : CubeBoundary) (n : ℕ) (offset : K → I → CubeSite d)
    (u : CubeSite d × K) :
    (cubeNeighbors mode n offset u).card ≤ Fintype.card I * (Fintype.card K * Fintype.card I) := by
  classical
  unfold cubeNeighbors
  exact Finset.card_image_le.trans (by simp)

theorem cubeNeighbors_union_card (b c : CubeBoundary) (n m : ℕ) (offset : K → I → CubeSite d)
    (u : CubeSite d × K) :
    (cubeNeighbors b n offset u ∪ cubeNeighbors c m offset u).card ≤
      2 * (Fintype.card I * (Fintype.card K * Fintype.card I)) := by
  have h := Finset.card_union_le (cubeNeighbors b n offset u) (cubeNeighbors c m offset u)
  have hn := cubeNeighbors_card b n offset u
  have hm := cubeNeighbors_card c m offset u
  omega

/-- A geometric overlap of mutable slots produces one of the enumerated neighbors.
For periodic boundaries the second anchor must be a chosen box representative. -/
theorem cubeNeighbors_of_overlap (b : CubeBoundary) (n : ℕ) (offset : K → I → CubeSite d)
    (u v : CubeSite d × K) (i j : I)
    (hy : b = .periodic → InCenteredCube n v.1)
    (he : centerRepresentative b n (u.1 + offset u.2 i) =
      centerRepresentative b n (v.1 + offset v.2 j)) :
    v ∈ cubeNeighbors b n offset u := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(i, v.2, j), Finset.mem_univ _, Prod.ext ?_ rfl⟩
  cases b with
  | periodic => exact wrapped_neighbor_center _ _ _ _ (hy rfl) he
  | fixedExterior | openBoundary =>
    change u.1 + offset u.2 i = v.1 + offset v.2 j at he
    change u.1 + offset u.2 i - offset v.2 j = v.1
    rw [he, add_sub_cancel_right]

/-- Supremum norm in lattice units, including the zero-dimensional case. -/
def cubeSiteRadius (x : CubeSite d) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem cubeSiteRadius_le_iff (x : CubeSite d) (n : ℕ) :
    cubeSiteRadius x ≤ n ↔ InCenteredCube n x := by
  have h (z : ℤ) : z.natAbs ≤ n ↔ -(n : ℤ) ≤ z ∧ z ≤ (n : ℤ) := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]
  simp [cubeSiteRadius, Finset.sup_le_iff, h, InCenteredCube]

/-- Depth in layers of width (2R+1), clipped at zero outside the smaller cube. -/
def cubeLayerDepth (N R : ℕ) (x : CubeSite d) : ℕ :=
  (N - cubeSiteRadius x) / (2 * R + 1)

theorem cubeLayerDepth_level (N R j : ℕ) (x : CubeSite d) :
    j + 1 ≤ cubeLayerDepth N R x ↔ cubeSiteRadius x + (j + 1) * (2 * R + 1) ≤ N := by
  have hp : 0 < (j + 1) * (2 * R + 1) := Nat.mul_pos (by omega) (by omega)
  rw [cubeLayerDepth, Nat.le_div_iff_mul_le (by omega)]
  omega

theorem cubeLayerDepth_eventually (R j : ℕ) (x : CubeSite d) :
    ∀ᶠ N in Filter.atTop, j ≤ cubeLayerDepth N R x := by
  filter_upwards [Filter.eventually_ge_atTop (cubeSiteRadius x + (j + 1) * (2 * R + 1))] with N hN
  exact (Nat.le_succ j).trans ((cubeLayerDepth_level N R j x).mpr hN)

theorem cubeSlots_interior_of_depth (N R n : ℕ) (hN : N ≤ n)
    {x : CubeSite d} (hx : 0 < cubeLayerDepth N R x) (v : CubeSite d)
    (hv : InCenteredCube R v) : InCenteredCube n (x + v) := by
  have hx' := (cubeLayerDepth_level N R 0 x).mp hx
  simp only [zero_add, one_mul] at hx'
  intro i
  have hi := (cubeSiteRadius_le_iff x _).mp le_rfl i
  have hv' := hv i
  simp only [Pi.add_apply]
  omega

/-- On every candidate edge in either cube, the smaller-cube depth can fall by at most one.
Symmetry of actual overlaps gives the bound in the opposite direction. -/
theorem cubeLayerDepth_neighbor (b : CubeBoundary) (N R n : ℕ) (hN : N ≤ n)
    (offset : K → I → CubeSite d) (ho : ∀ k i, InCenteredCube R (offset k i))
    (u v : CubeSite d × K) (h : v ∈ cubeNeighbors b n offset u) :
    cubeLayerDepth N R u.1 ≤ cubeLayerDepth N R v.1 + 1 := by
  classical
  by_cases hz : cubeLayerDepth N R u.1 = 0
  · omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
  have hu := (cubeLayerDepth_level N R k u.1).mp hk.ge
  rw [Nat.add_mul, one_mul] at hu
  obtain ⟨⟨i, t, j⟩, _, rfl⟩ := Finset.mem_image.mp h
  let z := u.1 + offset u.2 i - offset t j
  have hrad : cubeSiteRadius z ≤ cubeSiteRadius u.1 + 2 * R := by
    apply (cubeSiteRadius_le_iff _ _).mpr
    intro l
    have ha := (cubeSiteRadius_le_iff u.1 _).mp le_rfl l
    have hb := ho u.2 i l
    have hc := ho t j l
    simp only [z, Pi.sub_apply, Pi.add_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    omega
  have hnz : InCenteredCube n z := (cubeSiteRadius_le_iff _ _).mp (by omega)
  have hrep : centerRepresentative b n z = z := by
    cases b <;> simp [centerRepresentative, wrapCubeSite_of_mem hnz]
  change cubeLayerDepth N R u.1 ≤ cubeLayerDepth N R (centerRepresentative b n z) + 1
  rw [hk, hrep]
  apply Nat.succ_le_succ
  cases k with
  | zero => omega
  | succ k => exact (cubeLayerDepth_level N R k z).mpr (by omega)

/-- Finite coordinate space of a centered box. -/
def cubeSites (d n : ℕ) : Finset (CubeSite d) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ)

@[simp] theorem mem_cubeSites {n : ℕ} {u : CubeSite d} :
    u ∈ cubeSites d n ↔ InCenteredCube n u := by
  simp [cubeSites, InCenteredCube, Fintype.mem_piFinset]

/-- Candidate mutable coordinates of an anchored local factor. For open cubes
an omitted crossing factor may have a nonempty candidate support. -/
noncomputable def cubeMutableSupport (b : CubeBoundary) (n : ℕ)
    (offset : K → I → CubeSite d) (u : CubeSite d × K) : Finset (↥(cubeSites d n)) := by
  classical
  exact Finset.univ.filter fun z => InCenteredCube n u.1 ∧
    ∃ i, (z : CubeSite d) = centerRepresentative b n (u.1 + offset u.2 i)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem mem_cubeMutableSupport (b : CubeBoundary) (n : ℕ)
    (offset : K → I → CubeSite d) (u : CubeSite d × K) (z : ↥(cubeSites d n)) :
    z ∈ cubeMutableSupport b n offset u ↔ InCenteredCube n u.1 ∧
      ∃ i, (z : CubeSite d) = centerRepresentative b n (u.1 + offset u.2 i) := by
  classical
  simp [cubeMutableSupport]

def cubePairGraph (b c : CubeBoundary) (n m : ℕ) (offset : K → I → CubeSite d) :
    SimpleGraph (CubeSite d × K) where
  Adj u v := u ≠ v ∧ (¬ Disjoint (cubeMutableSupport b n offset u) (cubeMutableSupport b n offset v) ∨
    ¬ Disjoint (cubeMutableSupport c m offset u) (cubeMutableSupport c m offset v))
  symm := ⟨fun u v h => ⟨h.1.symm, by simpa only [disjoint_comm] using h.2⟩⟩

theorem cubeNeighbors_of_shared_support (b : CubeBoundary) (n : ℕ)
    (offset : K → I → CubeSite d) (u v : CubeSite d × K)
    (h : ¬ Disjoint (cubeMutableSupport b n offset u) (cubeMutableSupport b n offset v)) :
    v ∈ cubeNeighbors b n offset u := by
  obtain ⟨z, h₁, h₂⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨_, i, hi⟩ := (mem_cubeMutableSupport ..).mp h₁
  obtain ⟨hv, j, hj⟩ := (mem_cubeMutableSupport ..).mp h₂
  exact cubeNeighbors_of_overlap b n offset u v i j (fun _ => hv) (hi.symm.trans hj)

theorem cubePairGraph_neighbors (b c : CubeBoundary) (n m : ℕ) (offset : K → I → CubeSite d)
    (u v : CubeSite d × K) (h : (cubePairGraph b c n m offset).Adj u v) :
    v ∈ cubeNeighbors b n offset u ∪ cubeNeighbors c m offset u :=
  Finset.mem_union.mpr (h.2.imp (cubeNeighbors_of_shared_support b n offset u v)
    (cubeNeighbors_of_shared_support c m offset u v))

theorem cubePairGraph_depth (b c : CubeBoundary) (n m R : ℕ) (offset : K → I → CubeSite d)
    (ho : ∀ k i, InCenteredCube R (offset k i)) (u v : CubeSite d × K)
    (h : (cubePairGraph b c n m offset).Adj u v) :
    cubeLayerDepth (min n m) R u.1 ≤ cubeLayerDepth (min n m) R v.1 + 1 := by
  rcases Finset.mem_union.mp (cubePairGraph_neighbors b c n m offset u v h) with h | h
  · exact cubeLayerDepth_neighbor b _ _ _ (min_le_left ..) _ ho u v h
  · exact cubeLayerDepth_neighbor c _ _ _ (min_le_right ..) _ ho u v h

end Geometry

section MarkedExhaustion

open MeasureTheory Filter
open scoped BigOperators Topology

universe uE vE wE

attribute [local instance] LocalProductSystem.coordFintype LocalProductSystem.coordDecidableEq
  LocalProductSystem.stateMeasurable LocalProductSystem.probability

/-- A marked finite product, with unit weights on every inactive label. -/
structure MarkedLocalBox (V : Type uE) [DecidableEq V] (x : V) (t : ℂ) where
  model : LocalProductSystem.{uE,vE,wE} V
  active : Finset V
  marker_absent : x ∉ active
  observable : ((j : model.Coord) → model.State j) → ℂ
  marker_eq : ∀ u, model.eval x u = t * observable u
  zero_off : ∀ i, i ∉ insert x active → ∀ u, model.eval i u = 0

namespace MarkedLocalBox

variable {V : Type*} [DecidableEq V] {x : V} {t : ℂ} (B : MarkedLocalBox V x t)

/-- The normalized insertion in the finite product before adding the marker. -/
noncomputable def expectation : ℂ :=
  markedExpectation (Measure.pi B.model.reference) B.model.eval B.active B.observable

/-- Ratio of the marked and unmarked partition integrals. -/
noncomputable def ratio : ℂ := B.model.partition (insert x B.active) / B.model.partition B.active

omit [DecidableEq V] in
theorem partition_eq_on_superset (M : LocalProductSystem V) {A S : Finset V} (h : A ⊆ S)
    (hoff : ∀ i ∈ S, i ∉ A → ∀ u, M.eval i u = 0) : M.partition S = M.partition A := by
  apply integral_congr_ae
  exact Eventually.of_forall fun u => (Finset.prod_subset h (fun i hi hn => by simp [hoff i hi hn u])).symm

/-- Both partition integrals are unchanged when computed on a common larger label set. -/
theorem partition_padding {S : Finset V} (h : insert x B.active ⊆ S) :
    B.model.partition S = B.model.partition (insert x B.active) ∧
      B.model.partition (S.erase x) = B.model.partition B.active := by
  constructor
  · exact partition_eq_on_superset _ h (fun i _ => B.zero_off i)
  · apply partition_eq_on_superset _ (Finset.subset_erase.mpr ⟨(Finset.subset_insert _ _).trans h, B.marker_absent⟩)
    intro i hi hin
    exact B.zero_off i (by simpa only [Finset.mem_insert, not_or] using And.intro (Finset.ne_of_mem_erase hi) hin)

theorem ratio_eq (ht : t ≠ 0) (hn : B.model.partition B.active ≠ 0) :
    B.ratio = 1 + t * B.expectation := by
  have hF : B.observable = fun u => B.model.eval x u / t := by
    funext u
    exact (eq_div_iff ht).mpr (by rw [B.marker_eq, mul_comm])
  have hbound (u) : ‖B.observable u‖ ≤ B.model.bound x / ‖t‖ := by
    rw [hF, norm_div]
    exact div_le_div_of_nonneg_right (B.model.norm_le x _) (norm_nonneg _)
  exact finiteProductPartition_insert_div _ B.model.eval B.active x B.marker_absent t B.observable
    B.marker_eq (fun i _ => B.model.measurable_eval i) B.model.bound (fun i _ _ => B.model.norm_le i _)
    (by rw [hF]; exact (B.model.measurable_eval x).div_const _) _ hbound hn

end MarkedLocalBox

/-- Geometry and moment identification shared by two finite products. -/
structure LocalBoxComparison {V : Type uE} [DecidableEq V] (M P : LocalProductSystem V) (D : ℕ) where
  graph : SimpleGraph V
  near : V → Finset V
  edge_mem : ∀ i j, graph.Adj i j → j ∈ near i
  degree_le : ∀ i, (near i).card ≤ D
  covers_left : M.Covers graph.Adj
  covers_right : P.Covers graph.Adj
  depth : V → ℕ
  step : ∀ i j, graph.Adj i j → depth i ≤ depth j + 1
  agree : ∀ C, (∀ y ∈ C, 0 < depth y) → M.moment C = P.moment C

namespace LocalBoxComparison

variable {V : Type*} [DecidableEq V] {x : V} {t : ℂ} {B P : MarkedLocalBox V x t} {D : ℕ}

theorem small (g : LocalBoxComparison B.model P.model D) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ degreeClusterRadius D) : LocalProductSystem.BoundarySmall g.graph.Adj ε :=
  fun S y _ => rootedCluster_degree_smallness g.graph g.near g.edge_mem D g.degree_le ε hε hsmall S y

/-- The forward ratio is nonzero and uniformly bounded in both box size and boundary data. -/
theorem forward_ratio (g : LocalBoxComparison B.model P.model D) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ degreeClusterRadius D) (hu : ∀ i, B.model.bound i ≤ ε) (ht : t ≠ 0) :
    B.ratio = 1 + t * B.expectation ∧ B.ratio ≠ 0 ∧ ‖B.ratio‖ ≤ 3 / 2 := by
  obtain ⟨_, hz, _, hR⟩ := B.model.partition_bounds g.covers_left hε hu ((g.small hε hsmall).partition_small hε)
  refine ⟨B.ratio_eq ht (hz _), div_ne_zero (hz _) (hz _), ?_⟩
  simpa only [MarkedLocalBox.ratio, Finset.erase_insert B.marker_absent] using
    hR (insert x B.active) x (Finset.mem_insert_self _ _)

/-- Inverse-ratio comparison on the union of the two active sets, including the marker. -/
theorem inverse_ratio (g : LocalBoxComparison B.model P.model D) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ degreeClusterRadius D) (hu : ∀ i, B.model.bound i ≤ ε)
    (hv : ∀ i, P.model.bound i ≤ ε) : ‖B.ratio⁻¹ - P.ratio⁻¹‖ ≤ 2 * (1/2 : ℝ) ^ g.depth x := by
  let S := insert x (B.active ∪ P.active)
  have hB := B.partition_padding (S := S) (Finset.insert_subset_insert _ Finset.subset_union_left)
  have hP := P.partition_padding (S := S) (Finset.insert_subset_insert _ Finset.subset_union_right)
  have h := B.model.inverseRatio_boundary_decay P.model hε g.covers_left g.covers_right hu hv
    (g.small hε hsmall) g.depth (fun _ _ _ hC _ hy => rootedCluster_depth_le g.graph g.depth g.step hC hy)
    g.agree S x (Finset.mem_insert_self _ _)
  simpa only [hB.1, hB.2, hP.1, hP.2, MarkedLocalBox.ratio, inv_div] using h

end LocalBoxComparison

/-- A comparison which is eventually geometric at each fixed radius suffices for a common
limit. The cutoff for a radius can depend on both boundary prescriptions. -/
theorem markedExpectation_common_limit_of_radius {σ : Type*} (s₀ : σ) {E r : σ → ℕ → ℂ} {t : ℂ}
    (ht : t ≠ 0) (he : ∀ s n, r s n = 1 + t * E s n) (hr : ∀ s n, r s n ≠ 0)
    (hb : ∀ s n, ‖r s n‖ ≤ 3/2)
    (hclose : ∀ a b R, ∃ K : ℕ, ∀ n m, K ≤ n → K ≤ m →
      ‖(r a n)⁻¹ - (r b m)⁻¹‖ ≤ 2 * (1/2 : ℝ) ^ R) :
    ∃ L, ∀ s, Tendsto (E s) atTop (𝓝 L) := by
  classical
  choose cutoff hcut using hclose s₀ s₀
  let φ (n : ℕ) := max n ((Finset.range (n+1)).sup cutoff)
  have hφ {R n : ℕ} (h : R ≤ n) : cutoff R ≤ φ n :=
    (Finset.le_sup (f := cutoff) (Finset.mem_range.mpr (by omega))).trans (Nat.le_max_right _ _)
  obtain ⟨L, hbase⟩ := markedExpectation_common_limit_of_geometric () (E := fun (_ : Unit) n => E s₀ (φ n))
    (r := fun _ n => r s₀ (φ n)) ht (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    (fun _ n => he s₀ (φ n)) (fun _ n => hr s₀ (φ n)) (fun _ n => hb s₀ (φ n))
    (fun _ _ n m R hn hm => hcut R (φ n) (φ m) (hφ hn) (hφ hm))
  let A := (3/2 : ℝ) * (3/2) / ‖t‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have herr : Tendsto (fun n : ℕ => A * (2 * (1/2 : ℝ) ^ n)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ)<1)).const_mul 2).const_mul A
  refine ⟨L, fun s => Metric.tendsto_atTop.mpr ?_⟩
  intro δ hδ
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 (δ/2) (by linarith))
  obtain ⟨K, hK⟩ := hclose s s₀ R
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hbase ()) (δ/2) (by linarith)
  let j := max K J
  have hφj : K ≤ φ j := (Nat.le_max_left K J).trans (Nat.le_max_left j _)
  refine ⟨K, fun n hn => ?_⟩
  have hdist : dist (E s n) (E s₀ (φ j)) ≤ A * (2 * (1/2 : ℝ) ^ R) := by
    rw [dist_eq_norm]
    exact (markedExpectation_sub_le_of_inverse_ratios ht (he s n) (he s₀ (φ j)) (hr s n)
      (hr s₀ (φ j)) (hb s n) (hb s₀ (φ j))).trans (mul_le_mul_of_nonneg_left (hK n (φ j) hn hφj) hA)
  have hl := hJ j (Nat.le_max_right K J)
  have heps := hR R le_rfl
  change dist (E s₀ (φ j)) L < δ / 2 at hl
  change A * (2 * (1/2 : ℝ) ^ R) < δ / 2 at heps
  exact lt_of_le_of_lt (dist_triangle (E s n) (E s₀ (φ j)) L) (by linarith)

/-- When the matched boxes obey the uniform smallness bound and their marked depth tends jointly
to infinity, their normalized insertions have a common limit. -/
theorem markedLocalBox_common_limit {V σ : Type*} [DecidableEq V] {x : V} {t : ℂ} (s₀ : σ)
    (box : σ → ℕ → MarkedLocalBox V x t) (D : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε ≤ degreeClusterRadius D) (hu : ∀ s n i, (box s n).model.bound i ≤ ε) (ht : t ≠ 0)
    (cmp : ∀ a b n m, LocalBoxComparison (box a n).model (box b m).model D)
    (exhaust : ∀ a b R, ∃ K : ℕ, ∀ n m, K ≤ n → K ≤ m → R ≤ (cmp a b n m).depth x) :
    ∃ L, ∀ s, Tendsto (fun n => (box s n).expectation) atTop (𝓝 L) := by
  have hf s n := (cmp s s n n).forward_ratio hε hsmall (hu s n) ht
  apply markedExpectation_common_limit_of_radius s₀ (r := fun s n => (box s n).ratio) ht
    (fun s n => (hf s n).1) (fun s n => (hf s n).2.1) (fun s n => (hf s n).2.2)
  intro a b R
  obtain ⟨K, hK⟩ := exhaust a b R
  refine ⟨K, fun n m hn hm => ?_⟩
  exact ((cmp a b n m).inverse_ratio hε hsmall (hu a n) (hu b m)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hK n m hn hm)) (by norm_num))

end MarkedExhaustion

section PartitionLog

namespace LocalProductSystem
variable {V : Type*} [DecidableEq V] (M : LocalProductSystem V) {adj : V → V → Prop}

/-- Summing logarithms of successive deletion ratios yields a finite-volume
logarithm bounded linearly in the number of factors. -/
theorem exists_partition_log (hc : M.Covers adj) {ε : ℝ} (hε : 0 ≤ ε)
    (hu : ∀ i, M.bound i ≤ ε) (hs : BoundarySmall adj ε) (S : Finset V) :
    ∃ ℓ : ℂ, Complex.exp ℓ = M.partition S ∧ ‖ℓ‖ ≤ (3/4:ℝ) * S.card := by
  obtain ⟨_, hn, hr, _⟩ := M.partition_bounds hc hε hu (hs.partition_small hε)
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨l, hl, hlow⟩ := ih
    let r := M.partition (insert x S) / M.partition S
    have hstep : ‖r - 1‖ ≤ 1/2 := by
      simpa [r, hx] using M.partition_step_near_one hc hε hu (hs.partition_small hε) hn hr
        (insert x S) x (Finset.mem_insert_self _ _)
    have hlog := Complex.norm_log_one_add_half_le_self hstep
    rw [add_sub_cancel] at hlog
    refine ⟨Complex.log r + l, ?_, ?_⟩
    · rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hn _) (hn _)), hl]
      exact div_mul_cancel₀ _ (hn _)
    · rw [Finset.card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one]
      linarith [norm_add_le (Complex.log r) l]

end LocalProductSystem
end PartitionLog

section ComplexResponse

open MeasureTheory Filter Topology

/-- Sufficient local action bound for a Mayer perturbation, including a complex
angle parameter. At real coupling this uses the same additive bound on its norm. -/
theorem angle_mayer_norm_bound (H z : ℂ) (q : ℝ) {a B δ : ℝ} (hH : ‖H‖ ≤ a)
    (hq : |q| ≤ B) (hδ : 0 ≤ δ) (hg : a + ‖z‖ * B ≤ Real.log (1 + δ)) :
    ‖Complex.exp (H + Complex.I * z * (q:ℂ)) - 1‖ ≤ δ := by
  let v := H + Complex.I * z * (q:ℂ)
  have he : ‖Complex.exp v - 1‖ ≤ Real.exp ‖v‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum v 1
  have hv : ‖v‖ ≤ Real.log (1 + δ) := by
    refine (norm_add_le _ _).trans ((add_le_add hH ?_).trans hg)
    simpa [norm_mul, Real.norm_eq_abs] using mul_le_mul_of_nonneg_left hq (norm_nonneg z)
  have := Real.exp_le_exp.mpr hv
  rw [Real.exp_log (by linarith)] at this
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Complex continuation of the finite-volume angle tilt. -/
noncomputable def complexTilt (μ : Measure X) (F : X → ℂ) (Q : X → ℝ) (z : ℂ) : ℂ :=
  ∫ x, F x * Complex.exp (z * ((Q x : ℂ) * Complex.I)) ∂μ

theorem complexTilt_real (F : X → ℂ) (Q : X → ℝ) (t : ℝ) :
    complexTilt μ F Q (t : ℂ) = tilt μ F Q t := by
  simp only [complexTilt, tilt, Complex.ofReal_mul, mul_assoc]

/-- Dominated differentiation of the entire finite-volume tilt. The bound on the
charge is finite-volume and may depend on the volume. -/
theorem hasDerivAt_complexTilt {F : X → ℂ} {Q : X → ℝ} {B : ℝ} (hB₀ : 0 ≤ B)
    (hF : Integrable F μ) (hQ : Measurable Q) (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) (z : ℂ) :
    HasDerivAt (complexTilt μ F Q)
      (Complex.I * complexTilt μ (fun x => (Q x : ℂ) * F x) Q z) z := by
  let p := fun (s : ℂ) (x : X) => Complex.exp (s * ((Q x : ℂ) * Complex.I))
  let C := Real.exp ((‖z‖ + 1) * B)
  have hp (s : ℂ) : Measurable (p s) := by dsimp [p]; fun_prop
  have hqc : Measurable (fun x => (Q x : ℂ)) := Complex.continuous_ofReal.measurable.comp hQ
  have hbound (x : X) (hx : |Q x| ≤ B) (s : ℂ) (hs : s ∈ Metric.ball z 1) : ‖p s x‖ ≤ C := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    have hrs : ‖s‖ ≤ ‖z‖ + 1 := by
      have hh := norm_add_le (s - z) z
      rw [sub_add_cancel] at hh
      rw [Metric.mem_ball, dist_eq_norm] at hs
      linarith
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hrs hx (abs_nonneg _) (by positivity)
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self (by norm_num)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun s x => F x * p s x)
    (F' := fun s x => Complex.I * ((Q x : ℂ) * F x) * p s x)
    (bound := fun x => ‖F x‖ * (B * C)) (s := Metric.ball z 1) (x₀ := z)
    (Metric.ball_mem_nhds _ (by norm_num))
    (Eventually.of_forall fun s => hF.aestronglyMeasurable.mul (hp s).aestronglyMeasurable)
    (hF.mul_bdd (hp z).aestronglyMeasurable (hB.mono fun x hx => hbound x hx z hz))
    ((aestronglyMeasurable_const.mul (hqc.aestronglyMeasurable.mul hF.aestronglyMeasurable)).mul
      (hp z).aestronglyMeasurable)
    (hB.mono fun x hx s hs => by
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ (B * ‖F x‖) * C := mul_le_mul (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
          (hbound x hx s hs) (norm_nonneg _) (mul_nonneg hB₀ (norm_nonneg _))
        _ = _ := by ring)
    (hF.norm.mul_const (B*C))
    (Eventually.of_forall fun x s _ => by
      simpa [p, mul_comm, mul_assoc, mul_left_comm] using
        ((((hasDerivAt_id s).mul_const ((Q x : ℂ)*Complex.I)).cexp).const_mul (F x)))
  change HasDerivAt (fun s : ℂ => ∫ x, F x * p s x ∂μ)
    (Complex.I * ∫ x, ((Q x : ℂ) * F x) * p z x ∂μ) z
  simpa only [mul_assoc, integral_const_mul] using h.2

@[simp] theorem complexTilt_zero (F : X → ℂ) (Q : X → ℝ) :
    complexTilt μ F Q 0 = ∫ x, F x ∂μ := by simp [complexTilt]

/-- At zero coupling the derivative of a normalized local insertion is its
connected correlation with the total charge, multiplied by i. -/
theorem hasDerivAt_complex_expectation_zero {W O : X → ℂ} {Q : X → ℝ} {B : ℝ}
    (hB₀ : 0 ≤ B) (hW : Integrable W μ) (hOW : Integrable (fun x => O x * W x) μ)
    (hQ : Measurable Q) (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) (hZ : (∫ x, W x ∂μ) ≠ 0) :
    HasDerivAt (fun z => complexTilt μ (fun x => O x * W x) Q z / complexTilt μ W Q z)
      (Complex.I * ((∫ x, (Q x : ℂ) * (O x * W x) ∂μ) * (∫ x, W x ∂μ) -
        (∫ x, O x * W x ∂μ) * ∫ x, (Q x : ℂ) * W x ∂μ) / (∫ x, W x ∂μ)^2) 0 := by
  have hn := hasDerivAt_complexTilt hB₀ hOW hQ hB 0
  have hd := hasDerivAt_complexTilt hB₀ hW hQ hB 0
  have h := hn.div hd (by simpa using hZ)
  simp only [complexTilt_zero] at h
  convert h using 1
  ring

/-- On any zero-free open domain the normalized finite-volume insertion is holomorphic. -/
theorem differentiableOn_complex_expectation {W O : X → ℂ} {Q : X → ℝ} {B : ℝ}
    (hB₀ : 0 ≤ B) (hW : Integrable W μ) (hOW : Integrable (fun x => O x * W x) μ)
    (hQ : Measurable Q) (hB : ∀ᵐ x ∂μ, |Q x| ≤ B) (U : Set ℂ)
    (hn : ∀ z ∈ U, complexTilt μ W Q z ≠ 0) :
    DifferentiableOn ℂ (fun z => complexTilt μ (fun x => O x * W x) Q z / complexTilt μ W Q z) U :=
  fun z hz => ((hasDerivAt_complexTilt hB₀ hOW hQ hB z).differentiableAt.div
    (hasDerivAt_complexTilt hB₀ hW hQ hB z).differentiableAt (hn z hz)).differentiableWithinAt

/-- The derivative of the thermodynamic limit is the limit of finite-volume
connected responses when the finite holomorphic expectations are uniformly
Cauchy in a complex neighborhood of zero. -/
theorem bulk_derivative_of_uniform_comparison (E : ℕ → ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hz : 0 ∈ U) (hd : ∀ n, DifferentiableOn ℂ (E n) U)
    (hc : ∀ δ > (0:ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ z ∈ U, ‖E n z - E m z‖ < δ)
    (D : ℕ → ℂ) (hD : ∀ n, HasDerivAt (E n) (D n) 0) :
    ∃ F : ℂ → ℂ, TendstoUniformlyOn E F atTop U ∧ DifferentiableOn ℂ F U ∧
      Tendsto D atTop (𝓝 (deriv F 0)) := by
  classical
  have hpt (z : ℂ) (h : z ∈ U) : CauchySeq (fun n => E n z) := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    obtain ⟨N, hN⟩ := hc δ hδ
    exact ⟨N, fun n hn m hm => by simpa [dist_eq_norm] using hN n hn m hm z h⟩
  let F : ℂ → ℂ := fun z => if h : z ∈ U then (cauchySeq_tendsto_of_complete (hpt z h)).choose else 0
  have hF (z : ℂ) (hz : z ∈ U) : Tendsto (fun n => E n z) atTop (𝓝 (F z)) := by
    simpa [F, hz] using (cauchySeq_tendsto_of_complete (hpt z hz)).choose_spec
  have huni : TendstoUniformlyOn E F atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := hc (δ/2) (half_pos hδ)
    filter_upwards [eventually_ge_atTop N] with n hn
    intro z h
    apply lt_of_le_of_lt _ (half_lt_self hδ)
    apply le_of_tendsto ((hF z h).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop N] with m hm
    simpa only [dist_eq_norm] using (hN m hm n hn z h).le
  have hd' : ∀ᶠ n in atTop, DifferentiableOn ℂ (E n) U := Eventually.of_forall hd
  refine ⟨F, huni, huni.tendstoLocallyUniformlyOn.differentiableOn hd' hU, ?_⟩
  simpa only [Function.comp_apply, funext fun n => (hD n).deriv] using
    (huni.tendstoLocallyUniformlyOn.deriv hd' hU).tendsto_at hz

end ComplexResponse

section CubeProductModels

open MeasureTheory

variable {d : ℕ} {K I X : Type*} [Fintype K] [DecidableEq K] [Fintype I] [MeasurableSpace X]

/-- Data shared by all finite boxes, with a distinguished species reserved for the origin. -/
structure CubeInteractionTable (d : ℕ) (K I X : Type*) [MeasurableSpace X] where
  reference : Measure X
  probability : IsProbabilityMeasure reference
  offset : K → I → CubeSite d
  formula : K → (I → X) → ℂ
  measurable : ∀ k, Measurable (formula k)
  bound : K → ℝ
  nonneg : ∀ k, 0 ≤ bound k
  norm_le : ∀ k a, ‖formula k a‖ ≤ bound k
  marker : K

attribute [local instance] CubeInteractionTable.probability

namespace CubeInteractionTable

variable (H : CubeInteractionTable d K I X)

/-- Read a mutable spin from a support configuration, with an exterior value as fallback. -/
noncomputable def readSupport {n : ℕ} (S : Finset (cubeSites d n))
    (exterior : CubeSite d → X) (a : S → X) (z : CubeSite d) : X := by
  classical
  exact if hz : z ∈ cubeSites d n then
    if hs : (⟨z, hz⟩ : cubeSites d n) ∈ S then a ⟨⟨z, hz⟩, hs⟩ else exterior z
    else exterior z

omit [Fintype K] [DecidableEq K] [Fintype I] in
theorem measurable_readSupport {n : ℕ} (S : Finset (cubeSites d n))
    (exterior : CubeSite d → X) (z : CubeSite d) :
    Measurable (fun a ↦ readSupport S exterior a z) := by
  classical
  unfold readSupport
  split_ifs <;> first | exact measurable_pi_apply _ | exact measurable_const

omit [Fintype K] [DecidableEq K] [Fintype I] in
theorem measurable_mayer_read {n : ℕ} (S : Finset (cubeSites d n)) (b : CubeBoundary)
    (u : CubeSite d × K) (exterior : CubeSite d → X) :
    Measurable (fun a ↦ cubeMayerFactor b n u.1 (H.offset u.2) (H.formula u.2)
      (readSupport S exterior a) exterior) := by
  classical
  cases b with
  | fixedExterior =>
    apply (H.measurable u.2).comp (Measurable.of_eval ?_)
    intro i
    change Measurable (fun a ↦ if InCenteredCube n (u.1 + H.offset u.2 i) then
      readSupport S exterior a _ else exterior _)
    split_ifs <;> first | apply measurable_readSupport | exact measurable_const
  | openBoundary =>
    unfold cubeMayerFactor
    split_ifs
    · exact (H.measurable u.2).comp (Measurable.of_eval fun i ↦ measurable_readSupport _ _ _)
    · exact measurable_const
  | periodic =>
    exact (H.measurable u.2).comp (Measurable.of_eval fun i ↦ measurable_readSupport _ _ _)

omit [Fintype K] [DecidableEq K] [Fintype I] in
theorem norm_mayer_le (b : CubeBoundary) (n : ℕ) (u : CubeSite d × K)
    (field exterior : CubeSite d → X) :
    ‖cubeMayerFactor b n u.1 (H.offset u.2) (H.formula u.2) field exterior‖ ≤ H.bound u.2 := by
  cases b with
  | fixedExterior | periodic => apply H.norm_le
  | openBoundary =>
    unfold cubeMayerFactor
    split_ifs
    · apply H.norm_le
    · simpa using H.nonneg u.2

/-- Every ordinary species is active at each anchor in the box. The marked species occurs once. -/
def enabled (u : CubeSite d × K) : Prop := u.2 ≠ H.marker ∨ u.1 = 0

/-- A finite product model for fixed exterior spins, omitted open-boundary interactions,
or periodic spin coordinates. Labels outside the box have zero perturbation. -/
noncomputable def localSystem (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X) :
    LocalProductSystem (CubeSite d × K) := by
  classical
  exact {
    Coord := cubeSites d n
    State := fun _ ↦ X
    reference := fun _ ↦ H.reference
    support := cubeMutableSupport b n H.offset
    perturbation := fun u a ↦ if InCenteredCube n u.1 ∧ H.enabled u then
      cubeMayerFactor b n u.1 (H.offset u.2) (H.formula u.2)
        (readSupport _ exterior a) exterior else 0
    measurable := fun u ↦ by
      split_ifs
      · apply H.measurable_mayer_read
      · exact measurable_const
    bound := fun u ↦ H.bound u.2
    norm_le := fun u a ↦ by
      split_ifs
      · apply H.norm_mayer_le
      · simpa using H.nonneg u.2 }

/-- Ordinary active labels, prior to insertion of the marked factor. -/
noncomputable def activeLabels (n : ℕ) : Finset (CubeSite d × K) :=
  (cubeSites d n ×ˢ Finset.univ).filter (fun u ↦ u.2 ≠ H.marker)

omit [Fintype I] in
theorem marker_notMem_active (n : ℕ) : (0, H.marker) ∉ H.activeLabels n := by
  simp [activeLabels]

theorem eval_zero_off (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X)
    {u : CubeSite d × K} (hu : u ∉ insert (0, H.marker) (H.activeLabels n)) (a) :
    (H.localSystem b n exterior).eval u a = 0 := by
  classical
  have hn : ¬ (InCenteredCube n u.1 ∧ H.enabled u) := by
    rintro ⟨h, hne | he⟩
    · exact hu (Finset.mem_insert_of_mem (by simp [activeLabels, h, hne]))
    · by_cases hk : u.2 = H.marker
      · exact hu (Finset.mem_insert.mpr (.inl (Prod.ext he hk)))
      · exact hu (Finset.mem_insert_of_mem (by simp [activeLabels, h, hk]))
  simp [LocalProductSystem.eval, localSystem, hn]

omit [Fintype K] [DecidableEq K] in
theorem covers_left (b c : CubeBoundary) (n m : ℕ) (exterior : CubeSite d → X) :
    (H.localSystem b n exterior).Covers (cubePairGraph b c n m H.offset).Adj :=
  fun _ _ h hu ↦ ⟨h, Or.inl hu⟩

omit [Fintype K] [DecidableEq K] in
theorem covers_right (b c : CubeBoundary) (n m : ℕ) (exterior : CubeSite d → X) :
    (H.localSystem c m exterior).Covers (cubePairGraph b c n m H.offset).Adj :=
  fun _ _ h hu ↦ ⟨h, Or.inr hu⟩

theorem sites_mono {N n : ℕ} (h : N ≤ n) : cubeSites d N ⊆ cubeSites d n := by
  intro u hu
  rw [mem_cubeSites, ← cubeSiteRadius_le_iff] at hu ⊢
  exact hu.trans h

omit [Fintype K] [DecidableEq K] in
theorem eval_interior (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X)
    (u : CubeSite d × K) (hanchor : InCenteredCube n u.1) (he : H.enabled u)
    (hslots : ∀ i, InCenteredCube n (u.1 + H.offset u.2 i)) (a : cubeSites d n → X) :
    (H.localSystem b n exterior).eval u a =
      H.formula u.2 (fun i ↦ a ⟨_, mem_cubeSites.mpr (hslots i)⟩) := by
  classical
  simp only [LocalProductSystem.eval, localSystem, ite_eq_left (And.intro hanchor he)]
  rw [cubeMayerFactor_interior b n _ _ _ _ _ hslots]
  congr 1
  funext i
  have hs : (⟨_, mem_cubeSites.mpr (hslots i)⟩ : cubeSites d n) ∈ cubeMutableSupport b n H.offset u := by
    apply (mem_cubeMutableSupport ..).mpr
    refine ⟨hanchor, i, ?_⟩
    cases b <;> simp [centerRepresentative, wrapCubeSite_of_mem (hslots i)]
  simp only [readSupport, dite_eq_left (mem_cubeSites.mpr (hslots i)), dite_eq_left hs]

omit [Fintype K] [DecidableEq K] in
/-- Every collection of factors with anchors of positive common depth has equal moments
in the two boxes, for arbitrary exterior fields and arbitrary boundary prescriptions. -/
theorem moment_eq_of_depth (b c : CubeBoundary) (n m R : ℕ)
    (exterior₁ exterior₂ : CubeSite d → X) (hoff : ∀ k i, InCenteredCube R (H.offset k i))
    (A : Finset (CubeSite d × K)) (hA : ∀ u ∈ A, 0 < cubeLayerDepth (min n m) R u.1) :
    (H.localSystem b n exterior₁).moment A = (H.localSystem c m exterior₂).moment A := by
  classical
  let N := min n m
  let G (u : CubeSite d × K) (a : cubeSites d N → X) : ℂ :=
    if h : H.enabled u ∧ ∀ i, InCenteredCube N (u.1 + H.offset u.2 i) then
      H.formula u.2 (fun i ↦ a ⟨_, mem_cubeSites.mpr (h.2 i)⟩) else 0
  have hG (u : CubeSite d × K) : Measurable (G u) := by
    unfold G
    split_ifs
    · exact (H.measurable u.2).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    · exact measurable_const
  have heval (b' : CubeBoundary) (s : ℕ) (hs : N ≤ s) (exterior : CubeSite d → X)
      (u : CubeSite d × K) (hu : u ∈ A) (a : cubeSites d s → X) :
      (H.localSystem b' s exterior).eval u a =
        G u (Finset.restrict₂ (π := fun _ : CubeSite d ↦ X) (sites_mono hs) a) := by
    have hpos := hA u hu
    have ha : InCenteredCube s u.1 := (cubeSiteRadius_le_iff _ _).mp (by
      have h := (cubeLayerDepth_level N R 0 u.1).mp hpos
      omega)
    have hslots (i : I) := cubeSlots_interior_of_depth N R N le_rfl hpos
      (H.offset u.2 i) (hoff u.2 i)
    by_cases he : H.enabled u
    · rw [H.eval_interior b' s exterior u ha he
        (fun i ↦ cubeSlots_interior_of_depth N R s hs hpos _ (hoff u.2 i)) a]
      simp [G, he, hslots, Finset.restrict₂]
    · simp [LocalProductSystem.eval, localSystem, G, he]
  apply integral_prod_eq_of_inner_box (X := fun _ : CubeSite d ↦ X) (fun _ ↦ H.reference)
    (sites_mono (Nat.min_le_left n m)) (sites_mono (Nat.min_le_right n m)) A
    (H.localSystem b n exterior₁).eval (H.localSystem c m exterior₂).eval G (fun u _ ↦ hG u)
  · exact heval b n (Nat.min_le_left n m) exterior₁
  · exact heval c m (Nat.min_le_right n m) exterior₂

end CubeInteractionTable
end CubeProductModels

section CubeLimit

open MeasureTheory Filter
open scoped BigOperators Topology

/-- Degree bound for the union of the overlap graphs of two cube prescriptions. -/
def cubeInteractionDegree (K I : Type*) [Fintype K] [Fintype I] : ℕ :=
  2 * (Fintype.card I * (Fintype.card K * Fintype.card I))

namespace CubeInteractionTable

variable {d : ℕ} {K I X : Type*} [Fintype K] [DecidableEq K] [Fintype I] [MeasurableSpace X]
  (H : CubeInteractionTable d K I X)

attribute [local instance] CubeInteractionTable.probability LocalProductSystem.coordFintype
  LocalProductSystem.coordDecidableEq LocalProductSystem.stateMeasurable LocalProductSystem.probability

/-- The measured insertion uses the original, unscaled observable at the origin. -/
noncomputable def cubeExpectation (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X) : ℂ :=
  let M := H.localSystem b n exterior
  markedExpectation (Measure.pi M.reference) M.eval (H.activeLabels n) (M.eval (0, H.marker))

noncomputable def markerMultiplier (t : ℂ) (k : K) : ℂ := if k = H.marker then t else 1

/-- Auxiliary scaling of the marker species. Ordinary translated interactions retain their weights. -/
noncomputable def markedBy (t : ℂ) : CubeInteractionTable d K I X := {
  H with
  formula := fun k a => H.markerMultiplier t k * H.formula k a
  measurable := fun k => measurable_const.mul (H.measurable k)
  bound := fun k => ‖H.markerMultiplier t k‖ * H.bound k
  nonneg := fun k => mul_nonneg (norm_nonneg _) (H.nonneg k)
  norm_le := fun k a => (norm_mul ..).trans_le (mul_le_mul_of_nonneg_left (H.norm_le k a) (norm_nonneg _)) }

omit [Fintype K] [Fintype I] [DecidableEq K] [MeasurableSpace X] in
theorem cubeMayerFactor_mul (b : CubeBoundary) (n : ℕ) (u : CubeSite d) (o : I → CubeSite d)
    (f : (I → X) → ℂ) (t : ℂ) (field exterior : CubeSite d → X) :
    cubeMayerFactor b n u o (fun a => t * f a) field exterior = t * cubeMayerFactor b n u o f field exterior := by
  cases b with
  | fixedExterior | periodic => rfl
  | openBoundary => simp only [cubeMayerFactor]; split_ifs <;> simp

omit [Fintype K] in
theorem eval_markedBy (t : ℂ) (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X)
    (u : CubeSite d × K) (a : cubeSites d n → X) :
    ((H.markedBy t).localSystem b n exterior).eval u a = H.markerMultiplier t u.2 * (H.localSystem b n exterior).eval u a := by
  classical
  simp only [LocalProductSystem.eval, localSystem, markedBy, enabled, cubeMayerFactor_mul]
  by_cases h : InCenteredCube n u.1 ∧ (u.2 ≠ H.marker ∨ u.1 = 0) <;> simp [h]
  exact Or.inl rfl

/-- The cube as a finite marked system, with a marker of adjustable strength. -/
noncomputable def markedBox (t : ℂ) (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X) :
    MarkedLocalBox (CubeSite d × K) (0, H.marker) t where
  model := (H.markedBy t).localSystem b n exterior
  active := H.activeLabels n
  marker_absent := H.marker_notMem_active n
  observable := (H.localSystem b n exterior).eval (0, H.marker)
  marker_eq := fun a => by simpa [markerMultiplier] using H.eval_markedBy t b n exterior (0, H.marker) a
  zero_off := fun _ h _ => (H.markedBy t).eval_zero_off b n exterior h _

theorem active_product_markedBy (t : ℂ) (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X)
    (a : cubeSites d n → X) :
    (∏ i ∈ H.activeLabels n, (1 + ((H.markedBy t).localSystem b n exterior).eval i a)) =
      ∏ i ∈ H.activeLabels n, (1 + (H.localSystem b n exterior).eval i a) := by
  apply Finset.prod_congr rfl
  intro i hi
  have hne : i.2 ≠ H.marker := (Finset.mem_filter.mp hi).2
  rw [H.eval_markedBy]
  simp [markerMultiplier, hne]

omit [Fintype K] [DecidableEq K] [Fintype I] [MeasurableSpace X] in
theorem markedExpectation_congr_product {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : α → Ω → ℂ) (S : Finset α) (F : Ω → ℂ)
    (h : ∀ a, (∏ i ∈ S, (1 + f i a)) = ∏ i ∈ S, (1 + g i a)) :
    markedExpectation μ f S F = markedExpectation μ g S F := by
  simp only [markedExpectation, finiteProductPartition, h]

@[simp] theorem markedBox_expectation (t : ℂ) (b : CubeBoundary) (n : ℕ) (exterior : CubeSite d → X) :
    (H.markedBox t b n exterior).expectation = H.cubeExpectation b n exterior := by
  exact markedExpectation_congr_product (Measure.pi fun _ : cubeSites d n => H.reference)
    ((H.markedBy t).localSystem b n exterior).eval (H.localSystem b n exterior).eval (H.activeLabels n)
    ((H.localSystem b n exterior).eval (0, H.marker)) (H.active_product_markedBy t b n exterior)

noncomputable def pairGeometry (t : ℂ) (b c : CubeBoundary) (n m R : ℕ)
    (e f : CubeSite d → X) (hoff : ∀ k i, InCenteredCube R (H.offset k i)) :
    LocalBoxComparison (H.markedBox t b n e).model (H.markedBox t c m f).model (cubeInteractionDegree K I) where
  graph := cubePairGraph b c n m H.offset
  near := fun u => cubeNeighbors b n H.offset u ∪ cubeNeighbors c m H.offset u
  edge_mem := cubePairGraph_neighbors b c n m H.offset
  degree_le := cubeNeighbors_union_card b c n m H.offset
  covers_left := (H.markedBy t).covers_left b c n m e
  covers_right := (H.markedBy t).covers_right b c n m f
  depth := fun u => cubeLayerDepth (min n m) R u.1
  step := cubePairGraph_depth b c n m R H.offset hoff
  agree := (H.markedBy t).moment_eq_of_depth b c n m R e f hoff

/-- Uniform smallness of the ordinary perturbations gives an explicit exponential comparison
of the normalized cube integrals and a common limit. Both the boundary prescription and the
exterior spin configuration may vary along the exhaustion. -/
theorem cubeExpectation_common_limit (R : ℕ) (hoff : ∀ k i, InCenteredCube R (H.offset k i))
    (hsmall : ∀ k, k ≠ H.marker → H.bound k ≤ degreeClusterRadius (cubeInteractionDegree K I)) :
    (∀ (b c : CubeBoundary) (n m : ℕ) (e f : CubeSite d → X),
      ‖H.cubeExpectation b n e - H.cubeExpectation c m f‖ ≤
        ((9/2 : ℝ) * (1 + H.bound H.marker) / degreeClusterRadius (cubeInteractionDegree K I)) *
          (1/2 : ℝ) ^ cubeLayerDepth (min n m) R (0 : CubeSite d)) ∧
    ∃ L, ∀ (mode : ℕ → CubeBoundary) (ext : ℕ → CubeSite d → X),
      Tendsto (fun n => H.cubeExpectation (mode n) n (ext n)) atTop (𝓝 L) := by
  classical
  let D := cubeInteractionDegree K I
  let ε := degreeClusterRadius D
  have hε : 0 < ε := degreeClusterRadius_pos _
  let scale := ε / (1 + H.bound H.marker)
  have hM : 0 < 1 + H.bound H.marker := by linarith [H.nonneg H.marker]
  have hscale : 0 < scale := div_pos hε hM
  let t : ℂ := scale
  have ht_norm : ‖t‖ = scale := by simp [t, Complex.norm_real, abs_of_pos hscale]
  have ht : t ≠ 0 := norm_pos_iff.mp (ht_norm ▸ hscale)
  have hu (b n e i) : (H.markedBox t b n e).model.bound i ≤ ε := by
    change ‖H.markerMultiplier t i.2‖ * H.bound i.2 ≤ ε
    by_cases h : i.2 = H.marker
    · rw [markerMultiplier, ite_eq_left h, ht_norm, h]
      calc
        _ ≤ scale * (1 + H.bound H.marker) := mul_le_mul_of_nonneg_left (by linarith) hscale.le
        _ = _ := div_mul_cancel₀ _ hM.ne'
    · simpa [markerMultiplier, h] using hsmall i.2 h
  have hforward (b n e) := (H.pairGeometry t b b n n R e e hoff).forward_ratio hε.le le_rfl (hu b n e) ht
  constructor
  · intro b c n m e f
    let g := H.pairGeometry t b c n m R e f hoff
    have hb := hforward b n e
    have hc := hforward c m f
    have A := markedExpectation_sub_le_of_inverse_ratios ht hb.1 hc.1 hb.2.1 hc.2.1 hb.2.2 hc.2.2
    have coeff : 0 ≤ (3/2 : ℝ) * (3/2) / ‖t‖ := by positivity
    have F := A.trans (mul_le_mul_of_nonneg_left (g.inverse_ratio hε.le le_rfl (hu b n e) (hu c m f)) coeff)
    rw [H.markedBox_expectation, H.markedBox_expectation, ht_norm] at F
    change _ ≤ (3/2 * (3/2) / scale) * (2 * (1/2 : ℝ) ^ cubeLayerDepth (min n m) R (0 : CubeSite d)) at F
    refine F.trans_eq ?_
    dsimp only [scale, ε, D]
    rw [div_div_eq_mul_div]
    ring
  · let σ := ℕ → CubeBoundary × (CubeSite d → X)
    obtain ⟨defaultSpin⟩ := nonempty_of_isProbabilityMeasure H.reference
    let s₀ : σ := fun _ => (.openBoundary, fun _ => defaultSpin)
    let box (s : σ) (n : ℕ) := H.markedBox t (s n).1 n (s n).2
    let cmp (a b : σ) (n m : ℕ) := H.pairGeometry t (a n).1 (b m).1 n m R (a n).2 (b m).2 hoff
    have ex (a b : σ) (r : ℕ) : ∃ K : ℕ, ∀ n m, K ≤ n → K ≤ m →
        r ≤ (cmp a b n m).depth (0, H.marker) := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (cubeLayerDepth_eventually R r (0 : CubeSite d))
      exact ⟨N, fun n m hn hm => hN (min n m) (le_min hn hm)⟩
    obtain ⟨L, hL⟩ := markedLocalBox_common_limit s₀ box D hε.le le_rfl (fun _ _ => hu _ _ _) ht cmp ex
    exact ⟨L, fun mode ext => by simpa [box] using hL (fun n => (mode n, ext n))⟩

/-- Under the degree-dependent bound on ordinary perturbations, each finite cube partition is
nonzero and has a logarithm bounded linearly by its number of unmarked labels. -/
theorem cubePartition_log_bounds
    (hsmall : ∀ k, k ≠ H.marker → H.bound k ≤ degreeClusterRadius (cubeInteractionDegree K I))
    (b : CubeBoundary) (n : ℕ) (e : CubeSite d → X) :
    (1/2 : ℝ) ^ (H.activeLabels n).card ≤ ‖(H.localSystem b n e).partition (H.activeLabels n)‖ ∧
      ∃ ℓ : ℂ, Complex.exp ℓ = (H.localSystem b n e).partition (H.activeLabels n) ∧
        ‖ℓ‖ ≤ (3/4 : ℝ) * (H.activeLabels n).card := by
  let D := cubeInteractionDegree K I
  let ε := degreeClusterRadius D
  let M := (H.markedBy 0).localSystem b n e
  let G := cubePairGraph b b n n H.offset
  let near := fun u => cubeNeighbors b n H.offset u ∪ cubeNeighbors b n H.offset u
  have hε : 0 ≤ ε := (degreeClusterRadius_pos _).le
  have cover : M.Covers G.Adj := (H.markedBy 0).covers_left b b n n e
  have hu (i) : M.bound i ≤ ε := by
    change ‖H.markerMultiplier 0 i.2‖ * H.bound i.2 ≤ ε
    by_cases h : i.2 = H.marker
    · simpa [markerMultiplier, h] using hε
    · simpa [markerMultiplier, h] using hsmall i.2 h
  have small : LocalProductSystem.BoundarySmall G.Adj ε := fun S x _ =>
    rootedCluster_degree_smallness G near (cubePairGraph_neighbors b b n n H.offset) D
      (cubeNeighbors_union_card b b n n H.offset) ε hε le_rfl S x
  have hZ : M.partition (H.activeLabels n) = (H.localSystem b n e).partition (H.activeLabels n) :=
    integral_congr_ae (Eventually.of_forall (H.active_product_markedBy 0 b n e))
  rw [← hZ]
  exact ⟨(M.partition_bounds cover hε hu (small.partition_small hε)).1 _, M.exists_partition_log cover hε hu small _⟩

/-- A common finite range, a uniform degree-dependent smallness bound on ordinary perturbations,
and a uniform bound on the observable give the uniform Cauchy criterion on the parameter set. -/
theorem cubeExpectation_uniformCauchyOn {γ : Type*} (T : γ → CubeInteractionTable d K I X) (U : Set γ)
    (R : ℕ) (hoff : ∀ p ∈ U, ∀ k i, InCenteredCube R ((T p).offset k i))
    (hsmall : ∀ p ∈ U, ∀ k, k ≠ (T p).marker → (T p).bound k ≤ degreeClusterRadius (cubeInteractionDegree K I))
    (M : ℝ) (hb : ∀ p ∈ U, (T p).bound (T p).marker ≤ M)
    (mode : ℕ → γ → CubeBoundary) (ext : ℕ → γ → CubeSite d → X) :
    UniformCauchySeqOn (fun n p => (T p).cubeExpectation (mode n p) n (ext n p)) atTop U := by
  let ε := degreeClusterRadius (cubeInteractionDegree K I)
  let A := (9/2 : ℝ) * (1 + max M 0) / ε
  have hε : 0 < ε := degreeClusterRadius_pos _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hlim : Tendsto (fun r : ℕ => A * (1/2 : ℝ)^r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)).const_mul A
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro δ hδ
  obtain ⟨r, hr⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 _ hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (cubeLayerDepth_eventually R r (0 : CubeSite d))
  refine ⟨N, fun n hn m hm p hp => ?_⟩
  have hcoef : (9/2 : ℝ) * (1 + (T p).bound (T p).marker) / ε ≤ A :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right ((hb p hp).trans (le_max_left M 0)) 1) (by norm_num)) hε.le
  rw [dist_eq_norm]
  refine (((T p).cubeExpectation_common_limit R (hoff p hp) (hsmall p hp)).1
    (mode n p) (mode m p) n m (ext n p) (ext m p)).trans_lt ?_
  apply lt_of_le_of_lt _ (hr r le_rfl)
  exact mul_le_mul hcoef (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hN (min n m) (le_min hn hm)))
    (by positivity) hA

end CubeInteractionTable
end CubeLimit

section CubeAngleAction

open MeasureTheory
open scoped BigOperators

variable {d : ℕ} {K I X : Type*} [Fintype K] [DecidableEq K] [Fintype I] [MeasurableSpace X]

/-- Real local charges, with the reserved marker entry specifying the observable at the origin. -/
structure CubeLocalCharge (K I X : Type*) [MeasurableSpace X] where
  value : K → (I → X) → ℝ
  measurable : ∀ k, Measurable (value k)
  bound : K → ℝ
  nonneg : ∀ k, 0 ≤ bound k
  abs_le : ∀ k u, |value k u| ≤ bound k

namespace CubeInteractionTable

variable (H : CubeInteractionTable d K I X) (q : CubeLocalCharge K I X)

/-- Use the ordinary entries of the table as local actions, insert their real charges in the
exponential, and use the real marker entry as the observable at the origin. -/
noncomputable def angleTable (z : ℂ) : CubeInteractionTable d K I X := by
  classical
  let bound (k : K) := Real.exp (H.bound k + ‖z‖ * q.bound k) - 1
  have hbound k : 0 ≤ bound k := sub_nonneg.mpr (Real.one_le_exp
    (add_nonneg (H.nonneg k) (mul_nonneg (norm_nonneg _) (q.nonneg k))))
  exact { H with
    formula := fun k a ↦ if k = H.marker then (q.value k a : ℂ)
      else Complex.exp (H.formula k a + Complex.I * z * (q.value k a : ℂ)) - 1
    measurable := fun k ↦ by
      have hm := Complex.continuous_ofReal.measurable.comp (q.measurable k)
      split_ifs
      · exact hm
      · exact (Complex.continuous_exp.measurable.comp
          ((H.measurable k).add (measurable_const.mul hm))).sub measurable_const
    bound := fun k ↦ if k = H.marker then q.bound k else bound k
    nonneg := fun k ↦ by split_ifs <;> first | apply q.nonneg | apply hbound
    norm_le := fun k a ↦ by
      split_ifs
      · simpa [Real.norm_eq_abs] using q.abs_le k a
      · apply angle_mayer_norm_bound _ _ _ (H.norm_le k a) (q.abs_le k a) (hbound k)
        simp [bound] }

/-- Open boxes retain a translated contribution only when every required spin lies in the box. -/
noncomputable def openTerm {Y : Type*} [Zero Y] (n : ℕ) (u : CubeSite d × K)
    (f : K → (I → X) → Y) (a : cubeSites d n → X) : Y := by
  classical
  exact if h : ∀ i, InCenteredCube n (u.1 + H.offset u.2 i) then
    f u.2 (fun i ↦ a ⟨_, mem_cubeSites.mpr (h i)⟩) else 0

omit [Fintype K] [DecidableEq K] in
theorem openTerm_measurable {Y : Type*} [Zero Y] [MeasurableSpace Y]
    (n : ℕ) (u : CubeSite d × K) (f : K → (I → X) → Y) (hf : ∀ k, Measurable (f k)) :
    Measurable (H.openTerm n u f) := by
  classical
  unfold openTerm
  split_ifs
  · exact (hf u.2).comp (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  · exact measurable_const

omit [Fintype K] [DecidableEq K] in
theorem eval_openTerm (n : ℕ) (e : CubeSite d → X) (u : CubeSite d × K)
    (hu : InCenteredCube n u.1) (he : H.enabled u) (a : cubeSites d n → X) :
    (H.localSystem .openBoundary n e).eval u a = H.openTerm n u H.formula a := by
  classical
  by_cases hs : ∀ i, InCenteredCube n (u.1 + H.offset u.2 i)
  · simpa [openTerm, hs] using H.eval_interior .openBoundary n e u hu he hs a
  · simp [LocalProductSystem.eval, localSystem, cubeMayerFactor, openTerm, hu, he, hs]

/-- The accumulated open-box charge and base Boltzmann weight. -/
noncomputable def openCharge (n : ℕ) (a : cubeSites d n → X) : ℝ :=
  ∑ u ∈ H.activeLabels n, H.openTerm n u q.value a

noncomputable def openBaseWeight (n : ℕ) (a : cubeSites d n → X) : ℂ :=
  Complex.exp (∑ u ∈ H.activeLabels n, H.openTerm n u H.formula a)

theorem openCharge_measurable (n : ℕ) : Measurable (H.openCharge q n) :=
  (H.activeLabels n).measurable_sum (fun u _ ↦ H.openTerm_measurable n u q.value q.measurable)

/-- Identity of the actual open-box spin density with its complex tilt.
Interactions crossing the boundary contribute zero action and zero charge. -/
theorem open_product_eq_tilt (z : ℂ) (n : ℕ) (e : CubeSite d → X) (a : cubeSites d n → X) :
    (∏ u ∈ (H.angleTable q z).activeLabels n,
      (1 + ((H.angleTable q z).localSystem .openBoundary n e).eval u a)) =
    H.openBaseWeight n a * Complex.exp (z * ((H.openCharge q n a : ℂ) * Complex.I)) := by
  classical
  let S := H.activeLabels n
  change (∏ u ∈ S, _) = _
  have hterm (u : CubeSite d × K) (hu : u ∈ S) :
      1 + ((H.angleTable q z).localSystem .openBoundary n e).eval u a =
        Complex.exp (H.openTerm n u H.formula a + z * ((H.openTerm (Y := ℝ) n u q.value a : ℂ) * Complex.I)) := by
    obtain ⟨hU, hne⟩ := Finset.mem_filter.mp hu
    have ha := mem_cubeSites.mp (Finset.mem_product.mp hU).1
    rw [(H.angleTable q z).eval_openTerm n e u ha (Or.inl hne)]
    by_cases hs : ∀ i, InCenteredCube n (u.1 + H.offset u.2 i)
    · have hmul (c : ℝ) : Complex.I * z * c = z * ((c : ℂ) * Complex.I) := by ring
      simp [openTerm, angleTable, hs, hne, hmul]
    · simp [openTerm, angleTable, hs]
  rw [Finset.prod_congr rfl hterm, ← Complex.exp_sum, Finset.sum_add_distrib, Complex.exp_add]
  congr 2
  simp [openCharge, S, Finset.mul_sum, Finset.sum_mul]

/-- The normalized origin observable in the concrete action table equals the ratio of
the two finite-volume complex tilts. -/
theorem cubeExpectation_eq_complexTilt (z : ℂ) (n : ℕ) (e : CubeSite d → X) :
    (H.angleTable q z).cubeExpectation .openBoundary n e =
      complexTilt (Measure.pi (fun _ : cubeSites d n ↦ H.reference))
        (fun a ↦ (H.openTerm (Y := ℝ) n (0, H.marker) q.value a : ℂ) * H.openBaseWeight n a)
        (H.openCharge q n) z /
      complexTilt (Measure.pi (fun _ : cubeSites d n ↦ H.reference))
        (H.openBaseWeight n) (H.openCharge q n) z := by
  have hO (a : cubeSites d n → X) :
      ((H.angleTable q z).localSystem .openBoundary n e).eval (0, H.marker) a =
        (H.openTerm (Y := ℝ) n (0, H.marker) q.value a : ℂ) := by
    have ha : InCenteredCube n (0 : CubeSite d) := fun i ↦ by simp
    rw [(H.angleTable q z).eval_openTerm n e _ ha (Or.inr rfl)]
    classical
    by_cases h : ∀ i, InCenteredCube n (H.offset H.marker i) <;>
      simp [openTerm, angleTable, h]
  let T := H.angleTable q z
  let μ := Measure.pi (fun _ : cubeSites d n ↦ H.reference)
  let w := fun a : cubeSites d n → X ↦ ∏ u ∈ T.activeLabels n,
    (1 + (T.localSystem .openBoundary n e).eval u a)
  change ((∫ a, (T.localSystem .openBoundary n e).eval (0, H.marker) a * w a ∂μ) /
    (∫ a, w a ∂μ)) = _
  unfold complexTilt
  congr 1
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun a ↦ by
      change ((H.angleTable q z).localSystem .openBoundary n e).eval (0, H.marker) a * w a = _
      rw [hO, show w a = _ from H.open_product_eq_tilt q z n e a]
      exact (mul_assoc _ _ _).symm
  · exact integral_congr_ae (Filter.Eventually.of_forall (H.open_product_eq_tilt q z n e))

open Filter Topology

attribute [local instance] CubeInteractionTable.probability

/-- The origin charge is evaluated with the same open-boundary convention as the action. -/
noncomputable def openObservable (n : ℕ) (a : cubeSites d n → X) : ℂ :=
  (H.openTerm (Y := ℝ) n (0, H.marker) q.value a : ℂ)

/-- Connected covariance of the origin charge with the total open-box charge at zero angle. -/
noncomputable def openConnected (n : ℕ) : ℂ :=
  let μ := Measure.pi (fun _ : cubeSites d n ↦ H.reference)
  let W := H.openBaseWeight n
  let O := H.openObservable q n
  let Q := H.openCharge q n
  ((∫ a, (Q a : ℂ) * (O a * W a) ∂μ) * (∫ a, W a ∂μ) -
    (∫ a, O a * W a ∂μ) * ∫ a, (Q a : ℂ) * W a ∂μ) / (∫ a, W a ∂μ)^2

omit [Fintype K] [DecidableEq K] in
theorem openTerm_abs_le (n : ℕ) (u : CubeSite d × K) (a : cubeSites d n → X) :
    |H.openTerm n u q.value a| ≤ q.bound u.2 := by
  classical
  unfold openTerm
  split_ifs
  · apply q.abs_le
  · simpa using q.nonneg u.2

theorem spin_integrability (n : ℕ) :
    let μ := Measure.pi (fun _ : cubeSites d n ↦ H.reference)
    Integrable (H.openBaseWeight n) μ ∧
      Integrable (fun a ↦ H.openObservable q n a * H.openBaseWeight n a) μ ∧
      ∀ a, |H.openCharge q n a| ≤ ∑ u ∈ H.activeLabels n, q.bound u.2 := by
  classical
  let μ := Measure.pi (fun _ : cubeSites d n ↦ H.reference)
  have hWm : Measurable (H.openBaseWeight n) :=
    Complex.continuous_exp.measurable.comp ((H.activeLabels n).measurable_sum
      (fun u _ ↦ H.openTerm_measurable n u H.formula H.measurable))
  have hW : Integrable (H.openBaseWeight n) μ := by
    refine ⟨hWm.aestronglyMeasurable, HasFiniteIntegral.of_bounded
      (C := Real.exp (∑ u ∈ H.activeLabels n, H.bound u.2)) (Eventually.of_forall ?_)⟩
    intro a
    apply (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    apply norm_sum_le_of_le
    intro u hu
    unfold openTerm
    split_ifs
    · apply H.norm_le
    · simpa using H.nonneg u.2
  have hOm : Measurable (H.openObservable q n) :=
    Complex.continuous_ofReal.measurable.comp (H.openTerm_measurable n _ q.value q.measurable)
  refine ⟨hW, hW.bdd_mul hOm.aestronglyMeasurable (c := q.bound H.marker)
    (Eventually.of_forall fun a ↦ ?_), fun a ↦ ?_⟩
  · simpa [openObservable, Real.norm_eq_abs] using H.openTerm_abs_le q n (0,H.marker) a
  · simpa [openCharge, Real.norm_eq_abs] using
      (norm_sum_le_of_le (H.activeLabels n) (fun u _ ↦
        (show ‖H.openTerm n u q.value a‖ ≤ q.bound u.2 by
          simpa [Real.norm_eq_abs] using H.openTerm_abs_le q n u a)))

theorem openPartition_eq_complexTilt (z : ℂ) (n : ℕ) (e : CubeSite d → X) :
    ((H.angleTable q z).localSystem .openBoundary n e).partition ((H.angleTable q z).activeLabels n) =
      complexTilt (Measure.pi (fun _ : cubeSites d n ↦ H.reference))
        (H.openBaseWeight n) (H.openCharge q n) z :=
  integral_congr_ae (Eventually.of_forall (H.open_product_eq_tilt q z n e))

/-- Finite-volume covariance derivative. All charge bounds and integrability conditions
follow from the local data, including at the boundary of the box. -/
theorem hasDerivAt_open_cubeExpectation (n : ℕ) (e : CubeSite d → X)
    (hn : (∫ a, H.openBaseWeight n a ∂Measure.pi (fun _ : cubeSites d n ↦ H.reference)) ≠ 0) :
    HasDerivAt (fun z ↦ (H.angleTable q z).cubeExpectation .openBoundary n e)
      (Complex.I * H.openConnected q n) 0 := by
  have h := H.spin_integrability q n
  simp_rw [H.cubeExpectation_eq_complexTilt]
  simpa only [openConnected, openObservable, mul_div_assoc] using
    (hasDerivAt_complex_expectation_zero (O := H.openObservable q n)
      (Finset.sum_nonneg (fun u _ ↦ q.nonneg u.2)) h.1 h.2.1 (H.openCharge_measurable q n)
      (Eventually.of_forall h.2.2) hn)

/-- On a complex disk satisfying the small-coupling bound the open-box expectations converge
uniformly to a holomorphic insertion. Its derivative at zero is the thermodynamic limit
of the finite connected covariances multiplied by i. -/
theorem open_bulk_covariance (R : ℕ) (hoff : ∀ k i, InCenteredCube R (H.offset k i))
    (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ k, k ≠ H.marker →
      Real.exp (H.bound k + ρ * q.bound k) - 1 ≤ degreeClusterRadius (cubeInteractionDegree K I))
    (exterior : ℕ → CubeSite d → X) :
    let U := Metric.ball (0 : ℂ) ρ
    ∃ F : ℂ → ℂ,
      TendstoUniformlyOn (fun n z ↦ (H.angleTable q z).cubeExpectation .openBoundary n (exterior n))
        F atTop U ∧ DifferentiableOn ℂ F U ∧
      Tendsto (fun n ↦ Complex.I * H.openConnected q n) atTop (𝓝 (deriv F 0)) := by
  classical
  let U := Metric.ball (0 : ℂ) ρ
  have hz₀ : (0 : ℂ) ∈ U := Metric.mem_ball_self hρ
  have hsmall (z : ℂ) (hz : z ∈ U) (k) (hk : k ≠ (H.angleTable q z).marker) :
      (H.angleTable q z).bound k ≤ degreeClusterRadius (cubeInteractionDegree K I) := by
    change k ≠ H.marker at hk
    have hzr : ‖z‖ ≤ ρ := le_of_lt (by simpa [U, Metric.mem_ball] using hz)
    simp only [angleTable, ite_eq_right hk]
    apply le_trans _ (hs k hk)
    exact sub_le_sub (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hzr (q.nonneg k)))) le_rfl
  have hZ (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      complexTilt (Measure.pi (fun _ : cubeSites d n ↦ H.reference)) (H.openBaseWeight n)
        (H.openCharge q n) z ≠ 0 := by
    rw [← H.openPartition_eq_complexTilt q z n (exterior n)]
    apply norm_pos_iff.mp
    exact lt_of_lt_of_le (pow_pos (by norm_num : (0:ℝ) < 1/2) _)
      ((H.angleTable q z).cubePartition_log_bounds (hsmall z hz) .openBoundary n (exterior n)).1
  apply bulk_derivative_of_uniform_comparison _ U Metric.isOpen_ball hz₀
  · intro n
    have h := H.spin_integrability q n
    simp_rw [H.cubeExpectation_eq_complexTilt]
    exact differentiableOn_complex_expectation (O := H.openObservable q n)
      (Finset.sum_nonneg (fun u _ ↦ q.nonneg u.2)) h.1 h.2.1 (H.openCharge_measurable q n)
      (Eventually.of_forall h.2.2) U (hZ n)
  · have hc := cubeExpectation_uniformCauchyOn (H.angleTable q) U R (fun _ _ ↦ hoff)
      hsmall (q.bound H.marker) (fun z _ ↦ by simp [angleTable])
      (fun _ _ ↦ .openBoundary) (fun n _ ↦ exterior n)
    simpa only [dist_eq_norm] using Metric.uniformCauchySeqOn_iff.mp hc
  · exact fun n ↦ H.hasDerivAt_open_cubeExpectation q n (exterior n) (by simpa using hZ n 0 hz₀)

/-- Along the real angle axis the connected covariances converge to minus i times
the real-parameter derivative of the same limiting observable. -/
theorem open_real_bulk_covariance (R : ℕ) (hoff : ∀ k i, InCenteredCube R (H.offset k i))
    (ρ : ℝ) (hρ : 0 < ρ) (hs : ∀ k, k ≠ H.marker →
      Real.exp (H.bound k + ρ * q.bound k) - 1 ≤ degreeClusterRadius (cubeInteractionDegree K I))
    (exterior : ℕ → CubeSite d → X) :
    ∃ F : ℂ → ℂ,
      TendstoUniformlyOn (fun n z ↦ (H.angleTable q z).cubeExpectation .openBoundary n (exterior n))
        F atTop (Metric.ball 0 ρ) ∧
      Tendsto (H.openConnected q) atTop (𝓝 (-Complex.I * deriv (fun t : ℝ ↦ F t) 0)) := by
  obtain ⟨F, hF, hd, hc⟩ := H.open_bulk_covariance q R hoff ρ hρ hs exterior
  have h₀ : (0 : ℂ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have ha := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds h₀)).hasDerivAt
  have hr : deriv (fun t : ℝ ↦ F t) 0 = deriv F 0 :=
    (HasDerivAt.comp_ofReal (z := 0) (by simpa using ha)).deriv
  refine ⟨F, hF, ?_⟩
  rw [hr]
  simpa only [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] using hc.const_mul (-Complex.I)

end CubeInteractionTable
end CubeAngleAction

noncomputable section BulkFlux

open MeasureTheory MeasureTheory.Measure Filter

variable {d : ℕ}

abbrev BoxEdge (d : ℕ) := LatticeSite d × Fin d

abbrev edgeBoxHaar (E : Finset (BoxEdge d)) : Measure (E → Circle) :=
  Measure.pi fun _ => linkHaar

/-- Extend a finite open-box configuration by the identity outside its edge set. -/
def boxEdgeRead (E : Finset (BoxEdge d)) (u : E → Circle) (e : BoxEdge d) : Circle :=
  if h : e ∈ E then u ⟨e, h⟩ else 1

def boxFaceLoop (E : Finset (BoxEdge d)) (x : LatticeSite d) (j k : Fin d)
    (u : E → Circle) : Circle :=
  circulation (plaquetteLinks (fun y l => boxEdgeRead E u (y,l)) x j k)

def boxFaceFlux (E : Finset (BoxEdge d)) (x : LatticeSite d) (j k : Fin d)
    (u : E → Circle) : ℝ := flux (boxFaceLoop E x j k u)

@[fun_prop] theorem boxEdgeRead_continuous (E : Finset (BoxEdge d)) (e : BoxEdge d) :
    Continuous (fun u => boxEdgeRead E u e) := by
  by_cases h : e ∈ E <;> simp [boxEdgeRead, h, continuous_apply, continuous_const]

theorem boxFaceLoop_continuous (E : Finset (BoxEdge d)) (x : LatticeSite d) (j k : Fin d) :
    Continuous (boxFaceLoop E x j k) := by
  unfold boxFaceLoop circulation plaquetteLinks
  dsimp only
  fun_prop (disch := exact boxEdgeRead_continuous _ _)

theorem boxFaceLoop_mul (E : Finset (BoxEdge d)) (x : LatticeSite d) (j k : Fin d)
    (u v : E → Circle) :
    boxFaceLoop E x j k (u * v) = boxFaceLoop E x j k u * boxFaceLoop E x j k v := by
  have hr (e : BoxEdge d) : boxEdgeRead E (u*v) e = boxEdgeRead E u e * boxEdgeRead E v e := by
    by_cases h : e ∈ E <;> simp [boxEdgeRead, h]
  simp [boxFaceLoop, circulation, plaquetteLinks, hr, mul_comm, mul_left_comm, mul_assoc]

def edgeTurn (E : Finset (BoxEdge d)) (e : BoxEdge d) (c : Circle) : E → Circle :=
  fun z => if z.val = e then c else 1

theorem boxFaceLoop_turn (E : Finset (BoxEdge d)) (x a : LatticeSite d)
    {j k : Fin d} (hjk : j ≠ k) (c : Circle) (he : (a,j) ∈ E) :
    boxFaceLoop E x j k (edgeTurn E (a,j) c) =
      (if x = a then c else 1) * (if latticeStep x k = a then c else 1)⁻¹ := by
  have hr (e : BoxEdge d) : boxEdgeRead E (edgeTurn E (a,j) c) e =
      if e = (a,j) then c else 1 := by
    by_cases h : e = (a,j)
    · subst e; simp [boxEdgeRead, edgeTurn, he]
    · by_cases hm : e ∈ E <;> simp [boxEdgeRead, edgeTurn, hm, h]
  simp [boxFaceLoop, circulation, plaquetteLinks, hr, hjk.symm]

theorem latticeStep_ne (x : LatticeSite d) (k : Fin d) : latticeStep x k ≠ x := by
  intro he
  have h := congrFun he k
  simp [latticeStep] at h

theorem private_horizontal (x y : LatticeSite d) (k : Fin d) (hne : x ≠ y) :
    ∃ a, (a = x ∨ a = latticeStep x k) ∧ y ≠ a ∧ latticeStep y k ≠ a := by
  by_cases h : latticeStep y k = x
  · refine ⟨latticeStep x k, Or.inr rfl, ?_, ?_⟩
    · intro he
      have h₁ := congrFun h k
      have h₂ := congrFun he k
      simp [latticeStep] at h₁ h₂
      omega
    · rw [h]; exact (latticeStep_ne x k).symm
  · exact ⟨x, Or.inl rfl, hne.symm, h⟩

/-- The horizontal bottom and top edges alone suffice for the Haar identities;
usual open plaquettes have both of these and both vertical edges in the box. -/
def HasHorizontalEdges (E : Finset (BoxEdge d)) (x : LatticeSite d) (j k : Fin d) : Prop :=
  (x,j) ∈ E ∧ (latticeStep x k,j) ∈ E

theorem integral_boxFaceFlux (E : Finset (BoxEdge d)) (x : LatticeSite d)
    {j k : Fin d} (hjk : j ≠ k) (hx : HasHorizontalEdges E x j k) :
    ∫ u, boxFaceFlux E x j k u ∂edgeBoxHaar E = 0 := by
  apply integral_eq_zero_of_mul_left_eq_neg (g := edgeTurn E (x,j) (-1))
  intro u
  simp [boxFaceFlux, boxFaceLoop_mul, boxFaceLoop_turn E x x hjk _ hx.1, latticeStep_ne, flux]

theorem integral_boxFaceFlux_mul_of_ne (E : Finset (BoxEdge d)) (x y : LatticeSite d)
    {j k : Fin d} (hjk : j ≠ k) (hne : x ≠ y) (hx : HasHorizontalEdges E x j k) :
    ∫ u, boxFaceFlux E x j k u * boxFaceFlux E y j k u ∂edgeBoxHaar E = 0 := by
  obtain ⟨a, ha, hy, hsy⟩ := private_horizontal x y k hne
  have he : (a,j) ∈ E := ha.elim (fun h => h ▸ hx.1) (fun h => h ▸ hx.2)
  have hxrot : boxFaceLoop E x j k (edgeTurn E (a,j) (-1)) = -1 := by
    rcases ha with h | h <;> subst a <;>
      simp [boxFaceLoop_turn E _ _ hjk _ he, latticeStep_ne, Ne.symm (latticeStep_ne x k)]
  have hyrot : boxFaceLoop E y j k (edgeTurn E (a,j) (-1)) = 1 := by
    simp [boxFaceLoop_turn E _ _ hjk _ he, hy, hsy]
  apply integral_eq_zero_of_mul_left_eq_neg (g := edgeTurn E (a,j) (-1))
  intro u
  simp [boxFaceFlux, flux, boxFaceLoop_mul, hxrot, hyrot]

theorem integral_boxFaceFlux_sq (E : Finset (BoxEdge d)) (x : LatticeSite d)
    {j k : Fin d} (hjk : j ≠ k) (hx : HasHorizontalEdges E x j k) :
    ∫ u, boxFaceFlux E x j k u ^ 2 ∂edgeBoxHaar E = 1 / 2 := by
  let f := boxFaceLoop E x j k
  have hf : Continuous f := boxFaceLoop_continuous ..
  have hsum : (∫ u, ((f u : ℂ).re ^ 2 + flux (f u) ^ 2) ∂edgeBoxHaar E) = 1 := by
    have hid (z : Circle) : (z : ℂ).re ^ 2 + flux z ^ 2 = 1 := by
      simpa [flux, Complex.normSq_apply, pow_two] using Circle.normSq_coe z
    simp [hid]
  rw [integral_add (f := fun u => (f u : ℂ).re ^ 2) (g := fun u => flux (f u)^2)
    (((Complex.continuous_re.comp continuous_subtypeVal).comp hf).pow 2
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((continuous_flux.comp hf).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hsum
  have hrot := integral_mul_left_eq_self (μ := edgeBoxHaar E) (fun u => flux (f u)^2)
    (edgeTurn E (x,j) quarterTurn)
  have ht : boxFaceLoop E x j k (edgeTurn E (x,j) quarterTurn) = quarterTurn := by
    simp [boxFaceLoop_turn E x x hjk _ hx.1, latticeStep_ne]
  have hp (u : E → Circle) : flux (f (edgeTurn E (x,j) quarterTurn * u)) =
      (f u : ℂ).re := by
    simp only [f, boxFaceLoop_mul, ht, flux, Circle.coe_mul,
      show (quarterTurn : ℂ) = Complex.I from rfl, Complex.I_mul_im]
  simp_rw [hp] at hrot
  change (∫ u, flux (f u) ^ 2 ∂edgeBoxHaar E) = 1 / 2
  linarith

/-- The oriented charge of the selected open plaquettes. -/
def boxFaceCharge (E : Finset (BoxEdge d)) (Λ : Finset (LatticeSite d)) (j k : Fin d)
    (u : E → Circle) : ℝ := ∑ x ∈ Λ, boxFaceFlux E x j k u

theorem openFaceCharge_response (E : Finset (BoxEdge d)) (Λ : Finset (LatticeSite d))
    {j k : Fin d} (hjk : j ≠ k) (hΛ : Λ.Nonempty)
    (hE : ∀ x ∈ Λ, HasHorizontalEdges E x j k) :
    let Q := boxFaceCharge E Λ j k
    HasDerivAt (fun t => tilt (edgeBoxHaar E) (fun u => (Q u : ℂ)) Q t /
      ((Λ.card : ℂ) * tilt (edgeBoxHaar E) (fun _ => 1) Q t)) (Complex.I / 2) 0 := by
  let F := fun x => boxFaceFlux E x j k
  let Q := boxFaceCharge E Λ j k
  have hc (x) : Continuous (F x) := continuous_flux.comp (boxFaceLoop_continuous ..)
  have hcQ : Continuous Q := continuous_finsetSum _ (fun x _ => hc x)
  have hi {f : (E → Circle) → ℝ} (hf : Continuous f) : Integrable f (edgeBoxHaar E) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : (∫ u, Q u ∂edgeBoxHaar E) = 0 := by
    change (∫ u, ∑ x ∈ Λ, F x u ∂edgeBoxHaar E) = 0
    rw [integral_finsetSum _ (fun x _ => hi (hc x))]
    exact Finset.sum_eq_zero fun x hx => integral_boxFaceFlux E x hjk (hE x hx)
  have hrow (x) (hx : x ∈ Λ) : (∫ u, F x u * Q u ∂edgeBoxHaar E) = 1/2 := by
    simp only [Q, boxFaceCharge, Finset.mul_sum]
    rw [integral_finsetSum Λ (f := fun y u => F x u * F y u)
      (fun y _ => hi ((hc x).mul (hc y)))]
    rw [Finset.sum_eq_single x]
    · simpa only [F, ← sq] using integral_boxFaceFlux_sq E x hjk (hE x hx)
    · intro y _ hne
      exact integral_boxFaceFlux_mul_of_ne E x y hjk hne.symm (hE x hx)
    · exact fun h => (h hx).elim
  have hsq : (∫ u, Q u ^ 2 ∂edgeBoxHaar E) = Λ.card / 2 := by
    have hpt (u) : Q u ^ 2 = ∑ x ∈ Λ, F x u * Q u := by
      rw [← Finset.sum_mul, sq]; rfl
    simp only [hpt]
    rw [integral_finsetSum Λ (f := fun x u => F x u * Q u) (fun x _ => hi ((hc x).mul hcQ))]
    calc
      _ = ∑ _x ∈ Λ, (1/2 : ℝ) := Finset.sum_congr rfl hrow
      _ = _ := by simp; ring
  have hv : (Λ.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hΛ).ne'
  have hb (u) : |Q u| ≤ (Λ.card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ Λ, |F x u| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Λ, (1 : ℝ) := Finset.sum_le_sum fun x _ => abs_flux_le_one _
      _ = _ := by simp
  have hmC : (∫ u, (Q u : ℂ) ∂edgeBoxHaar E) = 0 := by rw [integral_complex_ofReal, hmean]; simp
  have hsC : (∫ u, (Q u : ℂ) ^ 2 ∂edgeBoxHaar E) = (Λ.card : ℂ) / 2 := by
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, hsq]
    push_cast
    rfl
  have derivQ := hasDerivAt_normalized_zero (μ := edgeBoxHaar E) (F := fun _ => 1)
    (integrable_const _) hcQ.measurable (Eventually.of_forall hb) hv (by simp)
  simp only [mul_one, hmC, hsC, integral_const, probReal_univ, one_smul] at derivQ
  convert derivQ using 1
  field_simp
  ring

end BulkFlux

noncomputable section FaceHaar

open MeasureTheory MeasureTheory.Measure

variable {d : ℕ}

def siteBoxRead (S : Finset (LatticeSite d)) (u : S → Fin d → Circle)
    (x : LatticeSite d) (l : Fin d) : Circle := if h : x ∈ S then u ⟨x,h⟩ l else 1

@[fun_prop] theorem continuous_siteBoxRead (S : Finset (LatticeSite d))
    (x : LatticeSite d) (l : Fin d) : Continuous (fun u => siteBoxRead S u x l) := by
  by_cases hx : x ∈ S
  · simp only [siteBoxRead, dite_eq_left hx]
    exact (continuous_apply l).comp (continuous_apply _)
  · simp [siteBoxRead, hx, continuous_const]

def siteFaceHom (S Λ : Finset (LatticeSite d)) (j k : Fin d) :
    (S → Fin d → Circle) →* (Λ → Circle) where
  toFun u x := circulation (plaquetteLinks (siteBoxRead S u) x j k)
  map_one' := by
    have h (x : LatticeSite d) (l) : siteBoxRead S 1 x l = 1 := by
      by_cases h : x ∈ S <;> simp [siteBoxRead, h]
    ext x; simp [circulation, plaquetteLinks, h]
  map_mul' u v := by
    have h (x : LatticeSite d) (l) : siteBoxRead S (u * v) x l =
        siteBoxRead S u x l * siteBoxRead S v x l := by
      by_cases h : x ∈ S <;> simp [siteBoxRead, h]
    funext x
    simp [circulation, plaquetteLinks, h, mul_comm, mul_assoc, mul_left_comm]

@[fun_prop] theorem continuous_siteFaceHom (S Λ : Finset (LatticeSite d)) (j k : Fin d) :
    Continuous (siteFaceHom S Λ j k) := by
  apply continuous_pi
  intro x
  change Continuous fun u => circulation (plaquetteLinks (siteBoxRead S u) x j k)
  unfold circulation plaquetteLinks
  dsimp only
  fun_prop

/-- Anchors on the same transverse line and at strictly lower height. -/
def facesBelow (Λ : Finset (LatticeSite d)) (k : Fin d) (x : LatticeSite d) :
    Finset (↥Λ) := Finset.univ.filter fun a =>
      (∀ l, l ≠ k → a.val l = x l) ∧ a.val k < x k

theorem facesBelow_step (Λ : Finset (LatticeSite d)) (k : Fin d) (x : ↥Λ) :
    facesBelow Λ k (latticeStep x k) = insert x (facesBelow Λ k x) := by
  ext a
  simp only [facesBelow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  have hs (l : Fin d) (hl : l ≠ k) : latticeStep (↑x) k l = x.val l := by simp [latticeStep, hl]
  have hk : latticeStep (↑x) k k = x.val k + 1 := by simp [latticeStep]
  rw [hk]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ l (hl : l ≠ k) : a.val l = x.val l := (h₁ l hl).trans (hs _ hl)
    by_cases h : a.val k = x.val k
    · left; apply Subtype.ext; funext l
      by_cases he : l = k
      · simpa [he] using h
      · exact h₃ l he
    · exact Or.inr ⟨h₃, by omega⟩
  · rintro (rfl | ⟨h₁,h₂⟩)
    · exact ⟨fun l hl => (hs l hl).symm, by omega⟩
    · exact ⟨fun l hl => (h₁ l hl).trans (hs l hl).symm, by omega⟩

/-- Parallel open plaquettes can attain any prescribed collection of holonomies.
Horizontal links are obtained by taking successive products along the transverse axis. -/
theorem siteFaceHom_surjective (S Λ : Finset (LatticeSite d)) {j k : Fin d} (hjk : j ≠ k)
    (hs : ∀ x ∈ Λ, x ∈ S ∧ latticeStep x k ∈ S) :
    Function.Surjective (siteFaceHom S Λ j k) := by
  intro t
  let g (x : LatticeSite d) : Circle := ∏ a ∈ facesBelow Λ k x, (t a)⁻¹
  let u : S → Fin d → Circle := fun x l => if l = j then g x else 1
  have hkread (y : LatticeSite d) : siteBoxRead S u y k = 1 := by
    by_cases h : y ∈ S <;> simp [siteBoxRead, u, h, hjk.symm]
  have hjread (y : LatticeSite d) (hy : y ∈ S) : siteBoxRead S u y j = g y := by
    simp [siteBoxRead, u, hy]
  refine ⟨u, ?_⟩
  funext x
  have hnot : x ∉ facesBelow Λ k x := by simp [facesBelow]
  have step : g (latticeStep x k) = (t x)⁻¹ * g x := by
    simp [g, facesBelow_step, hnot, mul_comm]
  obtain ⟨hx, hxk⟩ := hs x x.property
  change circulation (plaquetteLinks (siteBoxRead S u) x j k) = t x
  simp [circulation, plaquetteLinks, hkread, hjread _ hx, hjread _ hxk, step, mul_comm]

abbrev siteLinkHaar (d : ℕ) : Measure (Fin d → Circle) := Measure.pi fun _ => linkHaar

/-- The full parallel-face law under independent normalized Haar links. -/
theorem measurePreserving_siteFaceHom (S Λ : Finset (LatticeSite d)) {j k : Fin d} (hjk : j ≠ k)
    (hs : ∀ x ∈ Λ, x ∈ S ∧ latticeStep x k ∈ S) :
    MeasurePreserving (siteFaceHom S Λ j k)
      (Measure.pi fun _ : S => siteLinkHaar d) (Measure.pi fun _ : Λ => linkHaar) :=
  MonoidHom.measurePreserving (continuous_siteFaceHom S Λ j k)
    (siteFaceHom_surjective S Λ hjk hs) (by simp)

/-- The product formula holds for face-dependent weights. -/
theorem integral_siteFaceHom_product (S Λ : Finset (LatticeSite d)) {j k : Fin d}
    (hjk : j ≠ k) (hs : ∀ x ∈ Λ, x ∈ S ∧ latticeStep x k ∈ S)
    (w : ↥Λ → Circle → ℂ) (hw : ∀ a, Continuous (w a)) :
    (∫ u, ∏ a, w a (siteFaceHom S Λ j k u a) ∂Measure.pi (fun _ : S => siteLinkHaar d)) =
      ∏ a, ∫ z, w a z ∂linkHaar := by
  have hm := measurePreserving_siteFaceHom S Λ hjk hs
  let F (z : ↥Λ → Circle) := ∏ a, w a (z a)
  have hf : Continuous F := continuous_finsetProd _ (fun a _ => (hw a).comp (continuous_apply a))
  change (∫ u, F ((siteFaceHom S Λ j k) u) ∂_) = _
  rw [← integral_map_of_stronglyMeasurable hm.measurable hf.stronglyMeasurable, hm.map_eq]
  exact integral_fintype_prod_eq_prod w

/-- For continuous O and W with nonzero one-face weight integral, parallel faces in two distinct
directions with the two required horizontal links present obey the marked-mean identity. -/
theorem openFace_marked_expectation (S Λ : Finset (LatticeSite d)) {j k : Fin d}
    (hjk : j ≠ k) (hs : ∀ x ∈ Λ, x ∈ S ∧ latticeStep x k ∈ S) (p : ↥Λ)
    (O W : Circle → ℂ) (hO : Continuous O) (hW : Continuous W)
    (hn : (∫ z, W z ∂linkHaar) ≠ 0) :
    let χ := siteFaceHom S Λ j k
    let μ := Measure.pi fun _ : S => siteLinkHaar d
    (∫ u, O (χ u p) * ∏ a, W (χ u a) ∂μ) / (∫ u, ∏ a, W (χ u a) ∂μ) =
      (∫ z, O z * W z ∂linkHaar) / (∫ z, W z ∂linkHaar) := by
  classical
  let w (a : ↥Λ) (z : Circle) := (if a = p then O z else 1) * W z
  have hw (a) : Continuous (w a) := by
    by_cases h : a = p
    · simpa [w, h] using (show Continuous (fun z => O z * W z) from hO.mul hW)
    · simpa [w, h] using hW
  have hpt (z : ↥Λ → Circle) : ∏ a, w a (z a) = O (z p) * ∏ a, W (z a) := by
    simp only [w, Finset.prod_mul_distrib]
    simp
  dsimp only
  simp_rw [← hpt (siteFaceHom S Λ j k _)]
  rw [integral_siteFaceHom_product S Λ hjk hs w hw,
    integral_siteFaceHom_product S Λ hjk hs (fun _ => W) (fun _ => hW)]
  let Z := ∫ z, W z ∂linkHaar
  let tail := ∏ _a ∈ (Finset.univ : Finset (↥Λ)).erase p, Z
  have htail : tail ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => hn)
  have hrest : (∏ a ∈ (Finset.univ : Finset (↥Λ)).erase p, ∫ z, w a z ∂linkHaar) = tail := by
    apply Finset.prod_congr rfl
    intro a ha
    simp [w, (Finset.mem_erase.mp ha).1, Z]
  have split (f : ↥Λ → ℂ) : (∏ a, f a) = f p * ∏ a ∈ Finset.univ.erase p, f a :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  rw [split (fun a => ∫ z, w a z ∂linkHaar), split (fun _ => Z), hrest]
  change (∫ z, w p z ∂linkHaar) * tail / (Z * tail) = _
  simp only [mul_div_mul_right _ _ htail, w, ite_true, Z]

/-- The Fourier tilt of a single holonomy. -/
def facePhaseWeight (t : ℝ) (z : Circle) : ℂ :=
  Complex.exp ((t * flux z : ℝ) * Complex.I)

@[fun_prop] theorem continuous_facePhaseWeight (t : ℝ) : Continuous (facePhaseWeight t) := by
  unfold facePhaseWeight
  fun_prop

def openFaceMarkedAngle (S Λ : Finset (LatticeSite d)) (j k : Fin d) (p : ↥Λ) (t : ℝ) : ℂ :=
  let χ := siteFaceHom S Λ j k
  let μ := Measure.pi fun _ : S => siteLinkHaar d
  (∫ u, (flux (χ u p) : ℂ) * ∏ a, facePhaseWeight t (χ u a) ∂μ) /
    (∫ u, ∏ a, facePhaseWeight t (χ u a) ∂μ)

theorem openFaceMarkedAngle_eq (S Λ : Finset (LatticeSite d)) {j k : Fin d}
    (hjk : j ≠ k) (hs : ∀ x ∈ Λ, x ∈ S ∧ latticeStep x k ∈ S) (p : ↥Λ)
    {t : ℝ} (ht : |t| < 2) :
    openFaceMarkedAngle S Λ j k p t =
      tilt squareHaar (fun u => (squareFlux u : ℂ)) squareFlux t / squareCharacteristic t := by
  have hd : squareCharacteristic t = ∫ z, facePhaseWeight t z ∂linkHaar :=
    integral_circulation (facePhaseWeight t) (continuous_facePhaseWeight t)
  have ho : Continuous (fun z : Circle => (flux z : ℂ)) := Complex.continuous_ofReal.comp continuous_flux
  have hn : tilt squareHaar (fun u => (squareFlux u : ℂ)) squareFlux t =
      ∫ z, (flux z : ℂ) * facePhaseWeight t z ∂linkHaar :=
    integral_circulation _ (show Continuous (fun z => (flux z : ℂ) * facePhaseWeight t z) from
      ho.mul (continuous_facePhaseWeight t))
  have hnon : (∫ z, facePhaseWeight t z ∂linkHaar) ≠ 0 := by
    rw [← hd]
    exact squareCharacteristic_ne_zero_of_abs_lt_two ht
  have he := openFace_marked_expectation S Λ hjk hs p (fun z => (flux z : ℂ))
    (facePhaseWeight t) ho (continuous_facePhaseWeight t) hnon
  exact he.trans (congrArg₂ (· / ·) hn.symm hd.symm)

/-- Every marked open-box flux has the same local derivative throughout an exhaustion. -/
theorem openFaceMarkedAngle_response (S Λ : Finset (LatticeSite d)) {j k : Fin d}
    (hjk : j ≠ k) (hs : ∀ x ∈ Λ, x ∈ S ∧ latticeStep x k ∈ S) (p : ↥Λ) :
    HasDerivAt (openFaceMarkedAngle S Λ j k p) (Complex.I / 2) 0 := by
  apply squareFlux_response.congr_of_eventuallyEq
  have h : ∀ᶠ t : ℝ in nhds 0, |t| < 2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  exact h.mono (fun _ ht => openFaceMarkedAngle_eq S Λ hjk hs p ht)

/-- For distinct axes and boxes eventually containing the required horizontal links, all
sufficiently large finite boxes agree with the single-square function for real \|t\| < 2. Any
pointwise limit near zero therefore has derivative i/2. -/
theorem openFaceMarkedAngle_limit_response
    (S Λ : ℕ → Finset (LatticeSite d)) {j k : Fin d} (hjk : j ≠ k)
    (hs : ∀ᶠ n in Filter.atTop, ∀ x ∈ Λ n, x ∈ S n ∧ latticeStep x k ∈ S n)
    (p : ∀ n, ↥(Λ n)) (f : ℝ → ℂ)
    (hf : ∀ᶠ t in nhds 0, Filter.Tendsto
      (fun n => openFaceMarkedAngle (S n) (Λ n) j k (p n) t) Filter.atTop (nhds (f t))) :
    HasDerivAt f (Complex.I / 2) 0 := by
  apply squareFlux_response.congr_of_eventuallyEq
  have hr : ∀ᶠ t : ℝ in nhds 0, |t| < 2 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num)
  filter_upwards [hr, hf] with t ht htend
  apply tendsto_nhds_unique htend
  exact Filter.Tendsto.congr' (hs.mono fun n hn =>
    (openFaceMarkedAngle_eq (S n) (Λ n) hjk hn (p n) ht).symm) tendsto_const_nhds

end FaceHaar

noncomputable section GaugeBoxes

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- Slots needed to evaluate all four links of one coordinate plaquette. -/
def faceOffsets (j k : Fin d) : Fin 3 → CubeSite d :=
  ![0, Pi.single j 1, Pi.single k 1]

/-- At each site the spin is its tuple of outgoing links. -/
def faceInsertion (j k : Fin d) (a : Fin 3 → Fin d → Circle) : ℝ :=
  squareFlux ((a 0 j, a 1 k, (a 2 j)⁻¹), (a 0 k)⁻¹)

theorem faceInsertion_translate (j k : Fin d) (u : LatticeLinks d) (x : LatticeSite d) :
    faceInsertion j k (fun i => u (x + faceOffsets j k i)) = localFlux u x j k := by
  simp [faceInsertion, localFlux, plaquetteLinks, faceOffsets, latticeStep]

theorem continuous_faceInsertion (j k : Fin d) : Continuous (faceInsertion j k) := by
  apply continuous_flux.comp (continuous_circulation.comp _)
  fun_prop

theorem faceOffsets_bounded (j k : Fin d) (i : Fin 3) : InCenteredCube 1 (faceOffsets j k i) := by
  intro l
  fin_cases i <;> simp [faceOffsets, Pi.single_apply] <;> split_ifs <;> norm_num

/-- The untilted compact model has unit weight on each ordinary factor. -/
def gaugeBaseTable (j k : Fin d) : CubeInteractionTable d Bool (Fin 3) (Fin d → Circle) where
  reference := Measure.pi fun _ : Fin d => linkHaar
  probability := inferInstance
  offset := fun _ => faceOffsets j k
  formula := fun _ _ => 0
  measurable := fun _ => measurable_const
  bound := fun _ => 0
  nonneg := fun _ => le_rfl
  norm_le := by simp
  marker := true

/-- The ordinary species couples to the oriented flux. The marker inserts the same
flux at the origin. -/
def gaugeCharge (j k : Fin d) : CubeLocalCharge Bool (Fin 3) (Fin d → Circle) where
  value := fun _ => faceInsertion j k
  measurable := fun _ => (continuous_faceInsertion j k).measurable
  bound := fun _ => 1
  nonneg := fun _ => zero_le_one
  abs_le := fun _ _ => squareFlux_abs_le_one _

/-- One species of parallel plaquette actions `i z q` on independent Haar links. -/
def gaugeCubeTable (j k : Fin d) (z : ℂ) :=
  (gaugeBaseTable j k).angleTable (gaugeCharge j k) z

/-- Action-norm version of the admissible Mayer perturbation radius. -/
def actionRadius (D : ℕ) : ℝ := Real.log (1 + degreeClusterRadius D)

theorem actionRadius_pos (D : ℕ) : 0 < actionRadius D := by
  apply Real.log_pos
  linarith only [degreeClusterRadius_pos D]

theorem exp_sub_one_le_of_norm_le_actionRadius (D : ℕ) {z : ℂ} (hz : ‖z‖ ≤ actionRadius D) :
    Real.exp ‖z‖ - 1 ≤ degreeClusterRadius D := by
  have he := Real.exp_le_exp.mpr hz
  have hpos : 0 < 1 + degreeClusterRadius D := by linarith only [degreeClusterRadius_pos D]
  rw [actionRadius, Real.exp_log hpos] at he
  linarith only [he]

/-- Volume-independent sufficient coupling range for the compact plaquette model. -/
abbrev gaugeCubeRadius : ℝ := actionRadius (cubeInteractionDegree Bool (Fin 3))

theorem gaugeCubeRadius_pos : 0 < gaugeCubeRadius := actionRadius_pos _

theorem gaugeCube_small (j k : Fin d) {z : ℂ} (hz : ‖z‖ ≤ gaugeCubeRadius) :
    ∀ b, b ≠ (gaugeCubeTable j k z).marker →
      (gaugeCubeTable j k z).bound b ≤ degreeClusterRadius (cubeInteractionDegree Bool (Fin 3)) := by
  intro b hb
  cases b
  · change Real.exp (0 + ‖z‖ * 1) - 1 ≤ _
    rw [mul_one, zero_add]
    exact exp_sub_one_le_of_norm_le_actionRadius _ hz
  · exact (hb rfl).elim

/-- In the weak-coupling disk the compact gauge observable has the same limit
along every sequence of open, periodic and fixed-exterior cubes. -/
theorem gaugeCube_common_limit (j k : Fin d) {z : ℂ} (hz : ‖z‖ ≤ gaugeCubeRadius) :
    ∃ L, ∀ (mode : ℕ → CubeBoundary) (exterior : ℕ → CubeSite d → Fin d → Circle),
      Tendsto (fun n => (gaugeCubeTable j k z).cubeExpectation (mode n) n (exterior n))
        atTop (𝓝 L) :=
  ((gaugeCubeTable j k z).cubeExpectation_common_limit 1 (fun _ i => faceOffsets_bounded j k i)
    (gaugeCube_small j k hz)).2

end GaugeBoxes


noncomputable section GaugeLimit

open MeasureTheory Filter Topology
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- Anchors of the plaquettes whose three sites belong to the open cube. -/
def openCubeFaces (n : ℕ) (j k : Fin d) : Finset (CubeSite d) := by
  classical
  exact (cubeSites d n).filter fun x => ∀ i, InCenteredCube n (x + faceOffsets j k i)

theorem face_origin_mem (n : ℕ) (hn : 1 ≤ n) (j k : Fin d) :
    0 ∈ openCubeFaces n j k := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_cubeSites.mpr (fun l => by simp), ?_⟩
  intro i
  rw [zero_add, ← cubeSiteRadius_le_iff]
  exact ((cubeSiteRadius_le_iff _ _).mpr (faceOffsets_bounded j k i)).trans hn

theorem face_term_open (n : ℕ) (j k : Fin d) (x : CubeSite d) (s : Bool)
    (a : cubeSites d n → Fin d → Circle) :
    (gaugeBaseTable j k).openTerm n (x,s) (gaugeCharge j k).value a =
      if ∀ i, InCenteredCube n (x + faceOffsets j k i) then localFlux (siteBoxRead (cubeSites d n) a) x j k else 0 := by
  classical
  unfold CubeInteractionTable.openTerm
  split
  · rename_i h
    have hs : ∀ i, InCenteredCube n (x + faceOffsets j k i) := h
    have he : (fun i => a ⟨x + faceOffsets j k i, mem_cubeSites.mpr (hs i)⟩) =
        (fun i => siteBoxRead (cubeSites d n) a (x + faceOffsets j k i)) := by
      funext i l
      simp only [siteBoxRead, dite_eq_left (mem_cubeSites.mpr (hs i))]
    rw [ite_eq_left hs]
    simpa only [gaugeBaseTable, gaugeCharge] using
      (congrArg (faceInsertion j k) he).trans (faceInsertion_translate j k (siteBoxRead (cubeSites d n) a) x)
  · rename_i h
    exact (ite_eq_right (show ¬ ∀ i, InCenteredCube n (x + faceOffsets j k i) from h)).symm

theorem gaugeOpen_charge (n : ℕ) (j k : Fin d) (a : cubeSites d n → Fin d → Circle) :
    (gaugeBaseTable j k).openCharge (gaugeCharge j k) n a =
      ∑ u : openCubeFaces n j k, flux (siteFaceHom (cubeSites d n) (openCubeFaces n j k) j k a u) := by
  classical
  have ha : (gaugeBaseTable j k).activeLabels n = (cubeSites d n) ×ˢ ({false} : Finset Bool) := by
    ext ⟨x,b⟩
    cases b <;> simp [CubeInteractionTable.activeLabels, gaugeBaseTable]
  rw [CubeInteractionTable.openCharge, ha, Finset.sum_product]
  simp only [Finset.sum_singleton, face_term_open]
  rw [← Finset.sum_filter]
  change ∑ x ∈ openCubeFaces n j k, localFlux _ x j k = _
  rw [← Finset.sum_coe_sort]
  rfl

theorem gaugeOpen_base (n : ℕ) (j k : Fin d) (a : cubeSites d n → Fin d → Circle) :
    (gaugeBaseTable j k).openBaseWeight n a = 1 := by
  unfold CubeInteractionTable.openBaseWeight
  have hz (u : CubeSite d × Bool) : (gaugeBaseTable j k).openTerm n u (gaugeBaseTable j k).formula a = 0 := by
    unfold CubeInteractionTable.openTerm
    split_ifs <;> rfl
  simp [hz]

/-- A complex tilt of the oriented flux on one Haar-distributed link. -/
def gaugeFaceWeight (z : ℂ) (v : Circle) : ℂ := Complex.exp (z * ((flux v : ℂ) * Complex.I))

/-- Normalized one-face Haar expectation. -/
def gaugeFaceMean (z : ℂ) : ℂ :=
  (∫ v, (flux v : ℂ) * gaugeFaceWeight z v ∂linkHaar) / (∫ v, gaugeFaceWeight z v ∂linkHaar)

/-- Every open cube containing the marked face computes the one-face Haar ratio exactly. -/
theorem gaugeCube_open_eq_faceMean {j k : Fin d} (hjk : j ≠ k) (z : ℂ) (n : ℕ) (hn : 1 ≤ n)
    (e : CubeSite d → Fin d → Circle) :
    (gaugeCubeTable j k z).cubeExpectation .openBoundary n e = gaugeFaceMean z := by
  classical
  let S := cubeSites d n
  let Λ := openCubeFaces n j k
  let p : Λ := ⟨0, face_origin_mem n hn j k⟩
  let χ := siteFaceHom S Λ j k
  let μ := Measure.pi fun _ : S => siteLinkHaar d
  have hslots (x) (hx : x ∈ Λ) := (Finset.mem_filter.mp hx).2
  have hs (x) (hx : x ∈ Λ) : x ∈ S ∧ latticeStep x k ∈ S := by
    refine ⟨(Finset.mem_filter.mp hx).1, mem_cubeSites.mpr ?_⟩
    simpa [faceOffsets, latticeStep] using hslots x hx 2
  have hphase (a : S → Fin d → Circle) : Complex.exp (z * (((gaugeBaseTable j k).openCharge (gaugeCharge j k) n a : ℂ) * Complex.I)) =
      ∏ u : Λ, gaugeFaceWeight z (χ a u) := by
    rw [gaugeOpen_charge]
    simp only [Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum, Complex.exp_sum, gaugeFaceWeight, χ, S, Λ]
  have hmark (a : S → Fin d → Circle) :
      (gaugeBaseTable j k).openTerm n (0, (gaugeBaseTable j k).marker) (gaugeCharge j k).value a = flux (χ a p) := by
    rw [face_term_open, ite_eq_left (hslots _ p.property)]
    rfl
  let O := fun v : Circle => (flux v : ℂ)
  have hO : Continuous O := Complex.continuous_ofReal.comp continuous_flux
  have hW : Continuous (gaugeFaceWeight z) := Complex.continuous_exp.comp
    (continuous_const.mul (hO.mul continuous_const))
  rw [gaugeCubeTable, CubeInteractionTable.cubeExpectation_eq_complexTilt]
  unfold complexTilt
  simp only [gaugeOpen_base, hmark, hphase, mul_one, one_mul]
  change (∫ a, O (χ a p) * ∏ u, gaugeFaceWeight z (χ a u) ∂μ) /
    (∫ a, ∏ u, gaugeFaceWeight z (χ a u) ∂μ) = _
  by_cases hz : (∫ v, gaugeFaceWeight z v ∂linkHaar) = 0
  · have hden := integral_siteFaceHom_product S Λ hjk hs (fun _ => gaugeFaceWeight z) (fun _ => hW)
    have hzero : (∏ _u : Λ, ∫ v, gaugeFaceWeight z v ∂linkHaar) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) hz
    rw [show (∫ a, ∏ u, gaugeFaceWeight z (χ a u) ∂μ) = 0 from hden.trans hzero]
    simp [gaugeFaceMean, hz]
  · exact openFace_marked_expectation S Λ hjk hs p O (gaugeFaceWeight z) hO hW hz

/-- The common weak-coupling limit of the three cube prescriptions equals the one-face Haar mean. -/
theorem gaugeCube_tendsto_faceMean {j k : Fin d} (hjk : j ≠ k) {z : ℂ} (hz : ‖z‖ ≤ gaugeCubeRadius)
    (mode : ℕ → CubeBoundary) (exterior : ℕ → CubeSite d → Fin d → Circle) :
    Tendsto (fun n => (gaugeCubeTable j k z).cubeExpectation (mode n) n (exterior n)) atTop (𝓝 (gaugeFaceMean z)) := by
  obtain ⟨L, hL⟩ := gaugeCube_common_limit j k hz
  have hopen := hL (fun _ => .openBoundary) exterior
  have hid : (fun n => (gaugeCubeTable j k z).cubeExpectation .openBoundary n (exterior n)) =ᶠ[atTop]
      fun _ => gaugeFaceMean z := (eventually_ge_atTop 1).mono fun n hn => gaugeCube_open_eq_faceMean hjk z n hn (exterior n)
  have he : L = gaugeFaceMean z := tendsto_nhds_unique hopen (tendsto_const_nhds.congr' hid.symm)
  exact he ▸ hL mode exterior

/-- Derivative with respect to the real Fourier angle of the common cube limit. -/
theorem gaugeFaceMean_response : HasDerivAt (fun t : ℝ => gaugeFaceMean t) (Complex.I / 2) 0 := by
  apply squareFlux_response.congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  have hp (v : Circle) : gaugeFaceWeight t v = facePhaseWeight t v := by
    simp only [gaugeFaceWeight, facePhaseWeight, Complex.ofReal_mul, mul_assoc]
  have hd : squareCharacteristic t = ∫ v, facePhaseWeight t v ∂linkHaar :=
    integral_circulation (facePhaseWeight t) (continuous_facePhaseWeight t)
  have ho : Continuous (fun v : Circle => (flux v : ℂ) * facePhaseWeight t v) :=
    (Complex.continuous_ofReal.comp continuous_flux).mul (continuous_facePhaseWeight t)
  have hnum : tilt squareHaar (fun u => (squareFlux u : ℂ)) squareFlux t =
      ∫ v, (flux v : ℂ) * facePhaseWeight t v ∂linkHaar := integral_circulation _ ho
  simp only [gaugeFaceMean, hp, hd, hnum]

end GaugeLimit

/-- Literature coordinate for the finite-lattice extension. -/
def partitionProvenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2024cnp#EQ-01"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_192.CubeInteractionTable.cubePartition_log_bounds"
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
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_192.CubeInteractionTable.cubeExpectation_common_limit"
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
