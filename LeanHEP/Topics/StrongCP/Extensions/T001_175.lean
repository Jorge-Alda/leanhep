/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_66
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inner products on gauge slices and repeated winding cells

Ai:2024vfa (arXiv:2403.00747v1), `torus.tex`, lines 338–350, 395–412 and 500–510.
For invariant functions with integrable overlap on a product, integration
with an s-finite base measure and a probability measure on the group gives
the pairing on a graph. We compute the Jacobian for a nonzero affine change
of real parameter and for an interval map with continuous positive derivative
when the overlap is continuous on the image.

For the integer translation action on the real line we retain the phase
within each unit cell. The sum of translated overlaps factors into the
one-cell overlap times a finite Fourier kernel on the angular circle. The kernel's pairing with a twice continuously
differentiable test converges to the value at zero times the period.
Finally, we compute the Laplacian on a product of two functions in product
coordinates and in a constant metric with a mixed term.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section
namespace LeanHEP.Topics.StrongCP.WindingSlice

section Sections

open MeasureTheory

variable {X K : Type*} [Group K]

/-- Left translation on the second factor of a product. -/
def translate (g : K) (z : X × K) : X × K := (z.1, g * z.2)

theorem translate_free (g : K) (z : X × K) : translate g z = z ↔ g = 1 := by
  constructor
  · intro h
    have hg : g * z.2 = 1 * z.2 := by simpa [translate] using congrArg Prod.snd h
    exact mul_right_cancel hg
  · rintro rfl
    simp [translate]

/-- The orbits are precisely the fibers of the first projection. -/
theorem same_orbit_iff (z w : X × K) : (∃ g : K, translate g z = w) ↔ z.1 = w.1 := by
  constructor
  · rintro ⟨g, rfl⟩
    rfl
  · intro h
    exact ⟨w.2 * z.2⁻¹, Prod.ext h (by simp [translate, mul_assoc])⟩

def Invariant (ψ : X × K → ℂ) : Prop := ∀ g z, ψ (translate g z) = ψ z

theorem Invariant.fiber_eq {ψ : X × K → ℂ} (h : Invariant ψ) (x : X) (k l : K) :
    ψ (x, k) = ψ (x, l) := by
  simpa [translate, mul_assoc] using h (k * l⁻¹) (x, l)

/-- Product of wavefunctions entering the complex inner product. -/
def overlap (ψ χ : X × K → ℂ) (z : X × K) : ℂ := star (ψ z) * χ z

theorem overlap_fiber_eq {ψ χ : X × K → ℂ} (hψ : Invariant ψ) (hχ : Invariant χ)
    (x : X) (k l : K) : overlap ψ χ (x, k) = overlap ψ χ (x, l) := by
  unfold overlap
  rw [hψ.fiber_eq x k l, hχ.fiber_eq x k l]

/-- Each graph meets every translation orbit at a unique base point. -/
theorem graph_meets_orbit_once (s : X → K) (z : X × K) :
    ∃! x : X, ∃ g : K, translate g z = (x, s x) := by
  exact ⟨z.1, (same_orbit_iff _ _).2 rfl,
    fun _ hx => ((same_orbit_iff _ _).1 hx).symm⟩

/-- For invariant states with integrable overlap, the product of an s-finite base measure
and a probability measure on the group gives the pairing on any graph. One may take
normalized Haar measure on a compact group. -/
theorem product_pairing_eq_section [MeasurableSpace X] [MeasurableSpace K]
    (μ : Measure X) [SFinite μ] (ν : Measure K) [IsProbabilityMeasure ν]
    {ψ χ : X × K → ℂ} (hψ : Invariant ψ) (hχ : Invariant χ)
    (hint : Integrable (overlap ψ χ) (μ.prod ν)) (s : X → K) :
    (∫ z, overlap ψ χ z ∂μ.prod ν) = ∫ x, overlap ψ χ (x, s x) ∂μ := by
  rw [integral_prod _ hint]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [overlap_fiber_eq hψ hχ x _ (s x), integral_const, probReal_univ, one_smul]

theorem section_pairing_eq [MeasurableSpace X] (μ : Measure X)
    {ψ χ : X × K → ℂ} (hψ : Invariant ψ) (hχ : Invariant χ) (s t : X → K) :
    (∫ x, overlap ψ χ (x, s x) ∂μ) = ∫ x, overlap ψ χ (x, t x) ∂μ := by
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => overlap_fiber_eq hψ hχ x _ _)

/-- For invariant states and a ≠ 0, the graph parametrized by t ↦ (a t + b, s (a t + b))
carries |a| dt. The comparison graph may be chosen independently. -/
theorem affine_section_jacobian {ψ χ : ℝ × K → ℂ} (hψ : Invariant ψ) (hχ : Invariant χ)
    (s r : ℝ → K) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    |a| • (∫ t : ℝ, overlap ψ χ (a * t + b, s (a * t + b))) =
      ∫ x : ℝ, overlap ψ χ (x, r x) := by
  let f (x : ℝ) := overlap ψ χ (x, s x)
  change |a| • (∫ t : ℝ, (fun y => f (y + b)) (a * t)) = _
  rw [Measure.integral_comp_mul_left (fun y : ℝ => f (y + b)) a,
    integral_add_right_eq_self (μ := volume) f b, smul_smul, abs_inv,
    mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_smul]
  exact section_pairing_eq volume hψ hχ s r

/-- For invariant states, an interval map with continuous positive derivative contributes
its Jacobian when the overlap is continuous on the image of the interval. -/
theorem interval_section_jacobian {ψ χ : ℝ × K → ℂ} (hψ : Invariant ψ) (hχ : Invariant χ)
    (s r : ℝ → K) {a b : ℝ} {φ dφ : ℝ → ℝ}
    (hd : ∀ t ∈ Set.uIcc a b, HasDerivAt φ (dφ t) t)
    (hc : ContinuousOn dφ (Set.uIcc a b)) (hp : ∀ t ∈ Set.uIcc a b, 0 < dφ t)
    (hf : ContinuousOn (fun x => overlap ψ χ (x, r x)) (φ '' Set.uIcc a b)) :
    (∫ t in a..b, |dφ t| • overlap ψ χ (φ t, s (φ t))) =
      ∫ x in φ a..φ b, overlap ψ χ (x, r x) := by
  calc
    _ = ∫ t in a..b, dφ t • ((fun x => overlap ψ χ (x, r x)) ∘ φ) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp only [Function.comp_apply, abs_of_pos (hp t ht)]
      rw [overlap_fiber_eq hψ hχ (φ t) (s (φ t)) (r (φ t))]
    _ = _ := intervalIntegral.integral_deriv_smul_comp' hd hc hf

/-- For k ≠ 1, the constant graphs at 1 and k contain distinct representatives of the same
orbit. -/
theorem two_graphs_meet_one_orbit (x : X) {k : K} (hk : k ≠ 1) :
    (x, (1 : K)) ≠ (x, k) ∧ translate k (x, 1) = (x, k) := by
  exact ⟨fun h => hk (congrArg Prod.snd h).symm, by simp [translate]⟩

/-- For invariant states the two section pairings are equal, so giving each copy weight
one half recovers the pairing on either section. -/
theorem two_sheet_pairing [MeasurableSpace X] (μ : Measure X)
    {ψ χ : X × K → ℂ} (hψ : Invariant ψ) (hχ : Invariant χ) (k : K) :
    (∫ x, overlap ψ χ (x, 1) ∂μ) + (∫ x, overlap ψ χ (x, k) ∂μ) =
      2 * ∫ x, overlap ψ χ (x, 1) ∂μ := by
  rw [section_pairing_eq μ hψ hχ (fun _ => k) (fun _ => 1), two_mul]

/-- The invariant indicator of the unit interval in the base coordinate. -/
noncomputable def unitIntervalState (z : ℝ × K) : ℂ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) z.1

theorem unitIntervalState_invariant : Invariant (unitIntervalState (K := K)) := fun _ _ => rfl

omit [Group K] in
theorem unitIntervalState_pairing (k : K) :
    (∫ x : ℝ, overlap unitIntervalState unitIntervalState (x, k)) = 1 := by
  have hd (x : ℝ) : overlap unitIntervalState unitIntervalState (x, k) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x := by
    by_cases h : x ∈ Set.Ioc (0 : ℝ) 1 <;> simp [overlap, unitIntervalState, h]
  simp_rw [hd]
  rw [integral_indicator_const 1 measurableSet_Ioc, Real.volume_real_Ioc_of_le zero_le_one]
  simp

/-- Two disjoint constant graphs with coordinates x and 2t. Their unweighted squared
norms for the same invariant state are respectively 1 and 1/2. -/
theorem unequal_chart_weights {k : K} (hk : k ≠ 1) :
    (∀ x : ℝ, (x, (1 : K)) ≠ (x, k)) ∧
    (∫ x : ℝ, overlap unitIntervalState unitIntervalState (x, (1 : K))) = 1 ∧
    (∫ t : ℝ, overlap unitIntervalState unitIntervalState (2 * t, k)) = 1 / 2 := by
  refine ⟨fun x => (two_graphs_meet_one_orbit x hk).1, unitIntervalState_pairing 1, ?_⟩
  rw [Measure.integral_comp_mul_left (fun x : ℝ => overlap unitIntervalState unitIntervalState
    (x, k)) 2, unitIntervalState_pairing]
  norm_num [Complex.real_smul]

end Sections

section Cells

open BlochBoundary MeasureTheory Set Real
open scoped ComplexConjugate


/-- Unique half-open cell coordinates for the translation action of the integers. -/
def cellCoordinates : ℝ ≃ Set.Ico (0 : ℝ) 1 × ℤ where
  toFun x := (⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩, ⌊x⌋)
  invFun p := p.1 + (p.2 : ℝ)
  left_inv := Int.fract_add_floor
  right_inv := by
    rintro ⟨⟨w, hw⟩, n⟩
    exact Prod.ext (Subtype.ext ((Int.fract_add_intCast w n).trans (Int.fract_eq_self.mpr hw)))
      (by simp [Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr hw])

lemma phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

lemma phase_conj (a : ℝ) : conj (phase a) = phase (-a) := by
  simp [phase, ← Complex.exp_conj]

lemma phase_difference (a b : ℝ) : conj (phase a) * phase b = phase (b - a) := by
  rw [phase_conj, ← phase_add]
  congr 1
  ring

/-- Extend values of the periodic factor on the unit cell to a Bloch state. -/
def blochLift (a : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ := phase (a * x) * u (Int.fract x)

theorem bloch_translate (a : ℝ) (u : ℝ → ℂ) (x : ℝ) (n : ℤ) :
    blochLift a u (x + n) = phase (a * n) * blochLift a u x := by
  simp only [blochLift, Int.fract_add_intCast, mul_add, phase_add]
  ring

/-- Every covariant state is reconstructed from its demodulated cell values. -/
theorem bloch_reconstruct (a : ℝ) (f : ℝ → ℂ)
    (hf : ∀ (x : ℝ) (n : ℤ), f (x + n) = phase (a * n) * f x) (x : ℝ) :
    f x = blochLift a (fun w => conj (phase (a*w)) * f w) x := by
  have hx := hf (Int.fract x) ⌊x⌋
  rw [Int.fract_add_floor] at hx
  rw [hx, blochLift]
  have h : phase (a*x) = phase (a * Int.fract x) * phase (a * (⌊x⌋ : ℝ)) := by
    rw [← phase_add, ← mul_add, Int.fract_add_floor]
  rw [h]
  linear_combination -(phase (a * (⌊x⌋ : ℝ)) * f (Int.fract x)) * (unit (a * Int.fract x))

/-- Integration in the base cell. Endpoints have zero Lebesgue measure. -/
def cellGram (a b : ℝ) (u v : ℝ → ℂ) : ℂ :=
  ∫ w in (0:ℝ)..1, phase ((b-a)*w) * (conj (u w) * v w)

/-- The translated overlap before integration. The integer supplies a
character in the angle difference; the coordinate within the cell remains. -/
lemma translated_integrand (a b w : ℝ) (n : ℤ) (u v : ℂ) :
    conj (phase (a * (w+n)) * u) * (phase (b * (w+n)) * v) =
      phase ((b-a)*n) * (phase ((b-a)*w) * (conj u * v)) := by
  rw [map_mul]
  calc
    _ = (conj (phase (a*(w+n))) * phase (b*(w+n))) * (conj u * v) := by ring
    _ = _ := by
      rw [phase_difference, show b*(w+n)-a*(w+n) = (b-a)*n + (b-a)*w by ring, phase_add]
      ring

theorem finite_cell_overlap (s : Finset ℤ) (a b : ℝ) (u v : ℝ → ℂ) :
    (∑ n ∈ s, ∫ w in (0:ℝ)..1,
      conj (phase (a*(w+n)) * u w) * (phase (b*(w+n)) * v w)) =
      (∑ n ∈ s, phase ((b-a)*n)) * cellGram a b u v := by
  simp_rw [translated_integrand, intervalIntegral.integral_const_mul]
  rw [Finset.sum_mul]
  rfl

/-- The same finite-cell identity evaluated on the lifted states themselves. -/
theorem finite_lift_overlap (s : Finset ℤ) (a b : ℝ) (u v : ℝ → ℂ) :
    (∑ n ∈ s, ∫ w in (0:ℝ)..1,
      conj (blochLift a u (w+n)) * blochLift b v (w+n)) =
      (∑ n ∈ s, phase ((b-a)*n)) * cellGram a b u v := by
  rw [← finite_cell_overlap]
  apply Finset.sum_congr rfl
  intro n _
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro w hw
  simp [blochLift, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hw.1.le, hw.2⟩]

theorem diagonal_cellGram (a : ℝ) (u v : ℝ → ℂ) :
    cellGram a a u v = ∫ w in (0:ℝ)..1, conj (u w) * v w := by
  simp [cellGram, phase]

/-- At fixed angle an orthonormal family on a cell has the same Gram matrix
after multiplication by the Bloch phase. -/
theorem normalized_cellGram {ι : Type*} [DecidableEq ι] (a : ℝ) (u : ι → ℝ → ℂ)
    (hu : ∀ i j, (∫ w in (0:ℝ)..1, conj (u i w) * u j w) = if i = j then 1 else 0)
    (i j : ι) : cellGram a a (u i) (u j) = if i = j then 1 else 0 := by
  rw [diagonal_cellGram, hu]

/-- Independent phase choices preserve the individual norms of the periodic
factors. Their mutual overlap on the cell can already be minus one. -/
theorem cell_normalization_phase_choice :
    (∫ _w in (0:ℝ)..1, conj (1 : ℂ) * 1) = 1 ∧
    (∫ _w in (0:ℝ)..1, conj (-1 : ℂ) * (-1)) = 1 ∧
    (∫ _w in (0:ℝ)..1, conj (1 : ℂ) * (-1)) = -1 := by
  simp

/-- The constant periodic factor gives plane waves at 0 and π with unit norm on one cell.
Their translation characters differ and their mutual overlap on that cell is nonzero. -/
theorem unequal_angle_overlap :
    phase 0 ≠ phase π ∧
    cellGram 0 0 (fun _ => 1) (fun _ => 1) = 1 ∧
    cellGram π π (fun _ => 1) (fun _ => 1) = 1 ∧
    cellGram 0 π (fun _ => 1) (fun _ => 1) ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc : (π : ℂ) * Complex.I ≠ 0 := mul_ne_zero hπ Complex.I_ne_zero
  have cross : cellGram 0 π (fun _ => 1) (fun _ => 1) =
      (-2 : ℂ) / ((π : ℂ) * Complex.I) := by
    simp only [cellGram, sub_zero, map_one, mul_one, phase, Complex.ofReal_mul]
    simp_rw [show ∀ w : ℝ, (π : ℂ) * (w : ℂ) * Complex.I =
      (π : ℂ) * Complex.I * w from fun w => by ring]
    rw [integral_exp_mul_complex hc]
    simp [Complex.exp_pi_mul_I]
    ring
  refine ⟨?_, ?_, ?_, cross ▸ div_ne_zero (by norm_num) hc⟩
  · norm_num [phase, Complex.exp_pi_mul_I]
  · simp [diagonal_cellGram]
  · simp [diagonal_cellGram]

end Cells

section FourierPairing

open Finset Filter MeasureTheory Real
open scoped FourierTransform Topology

local notation "τ" => (2 * Real.pi)
local instance angularPeriodPos : Fact (0 < τ) := ⟨by positivity⟩

/-- The finite sum of integer characters on the angular circle. -/
def finiteWindingKernel (s : Finset ℤ) (x : AddCircle τ) : ℂ :=
  ∑ k ∈ s, fourier k x

theorem angularCoeffOn_step {u v : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (v x) x) (hv : Continuous v)
    (hper : u τ = u 0) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn angularPeriodPos.out u n =
      ((Complex.I * (n : ℂ))⁻¹) * fourierCoeffOn angularPeriodPos.out v n := by
  rw [fourierCoeffOn_of_hasDerivAt angularPeriodPos.out hn
    (fun x _ => hu x) (hv.intervalIntegrable _ _), hper, sub_self, mul_zero, zero_sub]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hn]
  ring

theorem angularCoeffOn_bound (u : ℝ → ℂ) :
    ∃ B : ℝ, ∀ n : ℤ, ‖fourierCoeffOn angularPeriodPos.out u n‖ ≤ B := by
  have : Fact (0 < τ - 0) := ⟨by simpa only [sub_zero] using angularPeriodPos.out⟩
  let v := AddCircle.liftIoc (τ - 0) 0 u
  refine ⟨∫ x, ‖v x‖ ∂AddCircle.haarAddCircle, fun n => ?_⟩
  change ‖∫ x, fourier (-n) x • v x ∂AddCircle.haarAddCircle‖ ≤ _
  simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using
    (norm_integral_le_integral_norm (μ := AddCircle.haarAddCircle)
      (fun x => fourier (-n) x • v x))

/-- The Fourier coefficients of a twice continuously differentiable angular test are summable. -/
theorem summable_fourierCoeff_of_angular_contDiff_two
    (f : C(AddCircle τ, ℂ)) (hf : ContDiff ℝ 2 (fun x : ℝ => f (x : AddCircle τ))) :
    Summable (fourierCoeff f) := by
  let u := fun x : ℝ => f (x : AddCircle τ)
  have hu : ContDiff ℝ 2 u := hf
  have hv : ContDiff ℝ 1 (deriv u) := (contDiff_succ_iff_deriv.mp hu).2.2
  have hp : ∀ x : ℝ, u (x + τ) = u x := fun x => by
    simp only [u, AddCircle.coe_add_period]
  have hp₁ : deriv u τ = deriv u 0 := by
    have he : (fun x => u (x + τ)) = u := funext hp
    simpa only [deriv_comp_add_const, zero_add] using congrArg (fun g : ℝ → ℂ => deriv g 0) he
  obtain ⟨B, hB⟩ := angularCoeffOn_bound (deriv (deriv u))
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).mul_left B)
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with n hn
  have he : fourierCoeff f n = fourierCoeffOn angularPeriodPos.out u n := by
    rw [fourierCoeff_eq_intervalIntegral f n 0, fourierCoeffOn_eq_integral]
    simp only [fourier_coe_apply, zero_add, sub_zero, u]
  rw [he, angularCoeffOn_step (fun x => (hu.differentiable (by decide) x).hasDerivAt)
      hv.continuous (by simpa using hp 0) hn,
    angularCoeffOn_step (fun x => (hv.differentiable (by decide) x).hasDerivAt)
      hv.continuous_deriv_one hp₁ hn, norm_mul, norm_mul]
  simp only [norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  calc
    _ ≤ |(n : ℝ)|⁻¹ * (|(n : ℝ)|⁻¹ * B) := by gcongr; exact hB n
    _ = _ := by rw [← mul_assoc, ← mul_inv, ← sq, sq_abs]; ring

/-- With ordinary angular measure, the finite kernels converge on every C² periodic test
to evaluation at the origin multiplied by the circle length. -/
theorem tendsto_integral_finiteWindingKernel (f : C(AddCircle τ, ℂ))
    (hf : ContDiff ℝ 2 (fun x : ℝ => f (x : AddCircle τ))) :
    Tendsto (fun s : Finset ℤ => ∫ x : AddCircle τ, finiteWindingKernel s x * f x)
      atTop (𝓝 ((τ : ℂ) * f 0)) := by
  have hno : HasSum (fourierCoeff f) (f 0) := by
    simpa only [fourier_eval_zero, smul_eq_mul, mul_one] using
      has_pointwise_sum_fourier_series_of_summable
        (summable_fourierCoeff_of_angular_contDiff_two f hf) 0
  have hneg : HasSum (fun n : ℤ => fourierCoeff f (-n)) (f 0) :=
    (Equiv.neg ℤ).hasSum_iff.mpr hno
  have hfinite (s : Finset ℤ) :
      (∫ x : AddCircle τ, finiteWindingKernel s x * f x ∂AddCircle.haarAddCircle) =
      ∑ n ∈ s, fourierCoeff f (-n) := by
    simp only [finiteWindingKernel, Finset.sum_mul]
    rw [integral_finsetSum]
    · simp only [fourierCoeff, neg_neg, smul_eq_mul]
    · intro k _
      exact ((fourier k).continuous.mul f.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hscale := (tendsto_const_nhds (x := (τ : ℂ))).mul
    (show Tendsto (fun s : Finset ℤ => ∑ n ∈ s, fourierCoeff f (-n)) atTop (𝓝 (f 0)) from hneg)
  convert (hscale : Tendsto _ _ (𝓝 ((τ : ℂ) * f 0))) using 1
  funext s
  rw [← hfinite, AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure]
  simp [Complex.real_smul, Real.pi_pos.le]

open BlochBoundary Set
open scoped ComplexConjugate

/-- The angular difference in the half-open interval [−π, π). -/
def angleRep (x : AddCircle τ) : ℝ := AddCircle.equivIco τ (-π) x

lemma angleRep_zero : angleRep 0 = 0 := by
  have h : (0 : ℝ) ∈ Set.Ico (-π) (-π + τ) := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  simpa only [angleRep, QuotientAddGroup.mk_zero] using AddCircle.equivIco_coe_of_mem h

lemma windingKernel_phase (s : Finset ℤ) (d : ℝ) :
    finiteWindingKernel s (d : AddCircle τ) = ∑ n ∈ s, phase (d * n) := by
  unfold finiteWindingKernel
  apply Finset.sum_congr rfl
  intro n _
  rw [fourier_coe_apply, phase]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Sum of overlaps on a finite set of translated cells. The states are
specified by their angles and the cell values of their periodic factors. -/
def repeatedGram (s : Finset ℤ) (a : ℝ) (u : C(ℝ, ℂ))
    (v : AddCircle τ → C(ℝ, ℂ)) (x : AddCircle τ) : ℂ :=
  ∑ n ∈ s, ∫ w in (0:ℝ)..1,
    conj (blochLift a u (w+n)) * blochLift (a + angleRep x) (v x) (w+n)

theorem repeatedGram_factor (s : Finset ℤ) (a : ℝ) (u : C(ℝ, ℂ))
    (v : AddCircle τ → C(ℝ, ℂ)) (x : AddCircle τ) :
    repeatedGram s a u v x =
      finiteWindingKernel s x * cellGram a (a + angleRep x) u (v x) := by
  rw [repeatedGram, finite_lift_overlap, add_sub_cancel_left, ← windingKernel_phase]
  simp [angleRep]

/-- Test the finite-cell overlap on one angular period. Regularity is
required of the cell overlap times the test across the angular cut.
The right hand side retains the ordinary fixed-angle cell inner product. -/
theorem tendsto_tested_cell_overlap (a : ℝ) (u : C(ℝ, ℂ)) (v : AddCircle τ → C(ℝ, ℂ))
    (test : C(AddCircle τ, ℂ))
    (hc : Continuous (fun x => cellGram a (a + angleRep x) u (v x) * test x))
    (hd : ContDiff ℝ 2 (fun t : ℝ =>
      cellGram a (a + angleRep (t : AddCircle τ)) u (v t) * test t)) :
    Tendsto (fun s : Finset ℤ => ∫ x : AddCircle τ, repeatedGram s a u v x * test x)
      atTop (𝓝 ((τ : ℂ) * ((∫ w in (0:ℝ)..1, conj (u w) * v 0 w) * test 0))) := by
  let f : C(AddCircle τ, ℂ) := ⟨_, hc⟩
  have hf := tendsto_integral_finiteWindingKernel f hd
  simpa only [repeatedGram_factor, mul_assoc, f, ContinuousMap.coe_mk,
    angleRep_zero, add_zero, diagonal_cellGram] using hf


/-- Suppose the continuous cell factors are orthonormal at the reference angle and the
one-cell overlap times the test is continuous on the circle with C² real lift. The
limiting pairing is 2π times the Kronecker delta times the test at zero. -/
theorem tested_orthonormal_overlap {ι : Type*} [DecidableEq ι]
    (a : ℝ) (e : AddCircle τ → ι → C(ℝ, ℂ)) (i j : ι) (test : C(AddCircle τ, ℂ))
    (horth : ∀ l m, (∫ w in (0:ℝ)..1, conj (e 0 l w) * e 0 m w) = if l = m then 1 else 0)
    (hc : Continuous (fun x => cellGram a (a + angleRep x) (e 0 i) (e x j) * test x))
    (hd : ContDiff ℝ 2 (fun t : ℝ =>
      cellGram a (a + angleRep (t : AddCircle τ)) (e 0 i) (e t j) * test t)) :
    Tendsto (fun s : Finset ℤ => ∫ x : AddCircle τ,
      repeatedGram s a (e 0 i) (fun d => e d j) x * test x)
      atTop (𝓝 ((τ : ℂ) * ((if i = j then 1 else 0) * test 0))) := by
  simpa only [horth] using tendsto_tested_cell_overlap a (e 0 i) (fun d => e d j) test hc hd

end FourierPairing

section Metric

/-- Coordinate expression for the Laplace–Beltrami operator. The inputs are the
volume density and the independent entries of the symmetric inverse metric. -/
noncomputable def coordinateLaplacian
    (ρ gxx gxy gyy f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (deriv (fun t => ρ t y * (gxx t y * deriv (fun s => f s y) t +
      gxy t y * deriv (f t) y)) x +
   deriv (fun t => ρ x t * (gxy x t * deriv (fun s => f s t) x +
      gyy x t * deriv (f x) t)) y) / ρ x y

/-- For positive r and s, the metric r(x)² dx² + s(y)² dy² gives the sum of the two line
operators on u(x)v(y). The factors are differentiable, and lu and lv are the stated
derivatives of their one-dimensional fluxes. -/
theorem coordinateLaplacian_product
    (r s u v du dv : ℝ → ℝ) (x y lu lv : ℝ)
    (hr : ∀ t, 0 < r t) (hs : ∀ t, 0 < s t)
    (hu : ∀ t, HasDerivAt u (du t) t) (hv : ∀ t, HasDerivAt v (dv t) t)
    (hlu : HasDerivAt (fun t => r t * ((r t) ^ 2)⁻¹ * du t) lu x)
    (hlv : HasDerivAt (fun t => s t * ((s t) ^ 2)⁻¹ * dv t) lv y) :
    coordinateLaplacian (fun a b => r a * s b) (fun a _ => ((r a) ^ 2)⁻¹)
        (fun _ _ => 0) (fun _ b => ((s b) ^ 2)⁻¹)
        (fun a b => u a * v b) x y =
      lu / r x * v y + u x * (lv / s y) := by
  unfold coordinateLaplacian
  simp only [zero_mul, add_zero, zero_add]
  have hx : (fun t => r t * s y *
        (((r t) ^ 2)⁻¹ * deriv (fun a => u a * v y) t)) =
      (fun t => (r t * ((r t) ^ 2)⁻¹ * du t) * (s y * v y)) := by
    funext t
    rw [((hu t).mul_const (v y)).deriv]
    ring
  have hy : (fun t => r x * s t *
        (((s t) ^ 2)⁻¹ * deriv (fun b => u x * v b) t)) =
      (fun t => (s t * ((s t) ^ 2)⁻¹ * dv t) * (r x * u x)) := by
    funext t
    rw [((hv t).const_mul (u x)).deriv]
    ring
  rw [hx, hy, (hlu.mul_const (s y * v y)).deriv,
      (hlv.mul_const (r x * u x)).deriv]
  field_simp [(hr x).ne', (hs y).ne']

/-- The constant inverse metric with rows `(2,1)` and `(1,1)` has
determinant one and is positive definite, so its volume density is one. -/
theorem mixedMetric_valid :
    (2 : ℝ) * 1 - 1 * 1 = 1 ∧
      ∀ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) → 0 < 2 * a ^ 2 + 2 * a * b + b ^ 2 := by
  constructor
  · norm_num
  · intro a b hab
    by_cases ha : a = 0
    · subst a
      simpa using sq_pos_of_ne_zero (hab.resolve_left (by simp))
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a + b)]

/-- On `f(x,y) = xy`, each differentiated off-diagonal flux contributes one. -/
theorem mixedMetric_on_product (x y : ℝ) :
    coordinateLaplacian (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 1)
        (fun _ _ => 1) (fun a b => a * b) x y = 2 := by
  unfold coordinateLaplacian
  simp only [deriv_mul_const_field, deriv_id'', one_mul, deriv_const_mul_id,
    div_one]
  rw [deriv_const_add_id, deriv_add_const, deriv_id'']
  norm_num

/-- At the origin, the separated product formula for the coordinate functions
would vanish for any choice of one-dimensional operator values `lx` and `ly`. -/
theorem mixedMetric_product_split_fails (lx ly : ℝ) :
    coordinateLaplacian (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 1)
        (fun _ _ => 1) (fun a b => a * b) 0 0 ≠ lx * 0 + 0 * ly := by
  rw [mixedMetric_on_product]
  norm_num

open scoped ContDiff

/-- Only the four partial derivatives in the two flux divergences are needed. -/
structure FluxRegularAt (ρ gxx gxy gyy : ℝ → ℝ → ℝ) (x y : ℝ) : Prop where
  xx_x : DifferentiableAt ℝ (fun t => ρ t y * gxx t y) x
  xy_x : DifferentiableAt ℝ (fun t => ρ t y * gxy t y) x
  xy_y : DifferentiableAt ℝ (fun t => ρ x t * gxy x t) y
  yy_y : DifferentiableAt ℝ (fun t => ρ x t * gyy x t) y

/-- The first-order coefficient obtained from one column of the inverse metric. -/
noncomputable def coordinateDrift (ρ gx gy : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (deriv (fun t => ρ t y * gx t y) x + deriv (fun t => ρ x t * gy x t) y) / ρ x y

/-- Expansion of both derivatives in the divergence formula for a smooth product. -/
theorem coordinateLaplacian_expand
    {ρ gxx gxy gyy : ℝ → ℝ → ℝ} {x y : ℝ}
    (hρ : 0 < ρ x y) (h : FluxRegularAt ρ gxx gxy gyy x y)
    {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    coordinateLaplacian ρ gxx gxy gyy (fun a b => u a * v b) x y =
      (gxx x y * deriv (deriv u) x + coordinateDrift ρ gxx gxy x y * deriv u x) * v y +
      u x * (gyy x y * deriv (deriv v) y + coordinateDrift ρ gxy gyy x y * deriv v y) +
      2 * gxy x y * deriv u x * deriv v y := by
  obtain ⟨hu₁, hu₂⟩ := contDiff_infty_iff_deriv.mp hu
  obtain ⟨hv₁, hv₂⟩ := contDiff_infty_iff_deriv.mp hv
  have du := (contDiff_infty_iff_deriv.mp hu₂).1 x
  have dv := (contDiff_infty_iff_deriv.mp hv₂).1 y
  unfold coordinateLaplacian coordinateDrift
  simp only [deriv_mul_const_field, deriv_const_mul_field]
  have hx : (fun t => ρ t y * (gxx t y * (deriv u t * v y) +
      gxy t y * (u t * deriv v y))) =
      fun t => (ρ t y * gxx t y * deriv u t) * v y +
        (ρ t y * gxy t y * u t) * deriv v y := by funext t; ring
  have hy : (fun t => ρ x t * (gxy x t * (deriv u x * v t) +
      gyy x t * (u x * deriv v t))) =
      fun t => (ρ x t * gxy x t * v t) * deriv u x +
        (ρ x t * gyy x t * deriv v t) * u x := by funext t; ring
  have dx₁ := ((h.xx_x.hasDerivAt.mul du.hasDerivAt).mul_const (v y))
  have dx₂ := ((h.xy_x.hasDerivAt.mul (hu₁ x).hasDerivAt).mul_const (deriv v y))
  have dy₁ := ((h.xy_y.hasDerivAt.mul (hv₁ y).hasDerivAt).mul_const (deriv u x))
  have dy₂ := ((h.yy_y.hasDerivAt.mul dv.hasDerivAt).mul_const (u x))
  have dx : deriv (fun t => (ρ t y * gxx t y * deriv u t) * v y +
      (ρ t y * gxy t y * u t) * deriv v y) x = _ := (dx₁.add dx₂).deriv
  have dy : deriv (fun t => (ρ x t * gxy x t * v t) * deriv u x +
      (ρ x t * gyy x t * deriv v t) * u x) y = _ := (dy₁.add dy₂).deriv
  rw [hx, hy, dx, dy]
  field_simp [hρ.ne']
  ring

/-- A centered quadratic realizes any prescribed value, slope and curvature. -/
theorem exists_smooth_jet (x p q r : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ f x = p ∧ deriv f x = q ∧ deriv (deriv f) x = r := by
  let f := fun t : ℝ => p + q * (t - x) + (r / 2) * ((t - x) * (t - x))
  have df : deriv f = fun t => q + r * (t - x) := by
    funext t
    have ht := (hasDerivAt_id' t).sub_const x
    have hd := ((ht.const_mul q).const_add p).add ((ht.mul ht).const_mul (r / 2))
    exact hd.deriv.trans (by ring)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · unfold f
    fun_prop
  · simp [f]
  · simp [df]
  · rw [df, ((((hasDerivAt_id' x).sub_const x).const_mul r).const_add q).deriv]
    ring

/-- At positive density, assume the four indicated partial derivatives of the weighted
flux coefficients exist. Agreement with the prescribed one-dimensional operators on every
smooth product at this point determines the two principal and two drift coefficients and
forces the mixed coefficient to vanish. These conditions also suffice. -/
theorem coordinateLaplacian_splitsAt_iff
    {ρ gxx gxy gyy : ℝ → ℝ → ℝ} {x y : ℝ}
    (hρ : 0 < ρ x y) (h : FluxRegularAt ρ gxx gxy gyy x y) (A B C D : ℝ) :
    (∀ u v : ℝ → ℝ, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      coordinateLaplacian ρ gxx gxy gyy (fun a b => u a * v b) x y =
        (A * deriv (deriv u) x + B * deriv u x) * v y +
        u x * (C * deriv (deriv v) y + D * deriv v y)) ↔
      gxx x y = A ∧ coordinateDrift ρ gxx gxy x y = B ∧
      gyy x y = C ∧ coordinateDrift ρ gxy gyy x y = D ∧ gxy x y = 0 := by
  constructor
  · intro heq
    have jets (p q r s t w : ℝ) :
        (gxx x y * r + coordinateDrift ρ gxx gxy x y * q) * s +
          p * (gyy x y * w + coordinateDrift ρ gxy gyy x y * t) + 2 * gxy x y * q * t =
        (A * r + B * q) * s + p * (C * w + D * t) := by
      obtain ⟨u, hu, up, uq, ur⟩ := exists_smooth_jet x p q r
      obtain ⟨v, hv, vs, vt, vw⟩ := exists_smooth_jet y s t w
      simpa only [coordinateLaplacian_expand hρ h hu hv, up, uq, ur, vs, vt, vw]
        using heq u v hu hv
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using jets 0 0 1 1 0 0
    · simpa using jets 0 1 0 1 0 0
    · simpa using jets 1 0 0 0 0 1
    · simpa using jets 1 0 0 0 1 0
    · simpa using jets 0 1 0 0 1 0
  · rintro ⟨hxx, hbx, hyy, hby, hxy⟩ u v hu hv
    simp [coordinateLaplacian_expand hρ h hu hv, hxx, hbx, hyy, hby, hxy]

/-- For positive density and the indicated differentiable weighted coefficients throughout
the plane, splitting on every smooth product is equivalent to matching the two principal
and two drift coefficients of the prescribed line operators and vanishing of the mixed
coefficient. -/
theorem coordinateLaplacian_splits_iff
    {ρ gxx gxy gyy : ℝ → ℝ → ℝ}
    (hρ : ∀ x y, 0 < ρ x y) (h : ∀ x y, FluxRegularAt ρ gxx gxy gyy x y)
    (A B C D : ℝ → ℝ) :
    (∀ x y (u v : ℝ → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ v →
      coordinateLaplacian ρ gxx gxy gyy (fun a b => u a * v b) x y =
        (A x * deriv (deriv u) x + B x * deriv u x) * v y +
        u x * (C y * deriv (deriv v) y + D y * deriv v y)) ↔
      ∀ x y, gxx x y = A x ∧ coordinateDrift ρ gxx gxy x y = B x ∧
        gyy x y = C y ∧ coordinateDrift ρ gxy gyy x y = D y ∧ gxy x y = 0 := by
  exact forall_congr' fun x => forall_congr' fun y =>
    coordinateLaplacian_splitsAt_iff (hρ x y) (h x y) (A x) (B x) (C y) (D y)

end Metric

def windingSliceSignature : ContributionSignature where
  github := "arossia94"
  model := "gpt-6.2-astra"
  reasoningEffort := .ultra

def sectionPairingProvenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-09"
  leanDecl := "LeanHEP.Topics.StrongCP.WindingSlice.product_pairing_eq_section"
  kind := .equation
  source := ⟨"Ai:2024vfa", "2403.00747v1", "torus.tex", 343, 346, some "inner:product:g.f."⟩
  assumptions := ["Ai:2024vfa#ASSUMP-06", "Ai:2024vfa#ASSUMP-07"]
  signedBy := windingSliceSignature

def windingPairingProvenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-11"
  leanDecl := "LeanHEP.Topics.StrongCP.WindingSlice.tested_orthonormal_overlap"
  kind := .equation
  source := ⟨"Ai:2024vfa", "2403.00747v1", "torus.tex", 398, 405, some "prod:nonnormalizable"⟩
  assumptions := ["Ai:2024vfa#ASSUMP-08"]
  validityLimits := ["Ai:2024vfa#LIMIT-01", "Ai:2024vfa#LIMIT-03"]
  signedBy := windingSliceSignature

def productCoordinatesProvenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#ASSUMP-09"
  leanDecl := "LeanHEP.Topics.StrongCP.WindingSlice.coordinateLaplacian_product"
  kind := .assumption
  source := ⟨"Ai:2024vfa", "2403.00747v1", "torus.tex", 504, 508,
    some "product:ansatz:indpendences"⟩
  signedBy := windingSliceSignature

end LeanHEP.Topics.StrongCP.WindingSlice
