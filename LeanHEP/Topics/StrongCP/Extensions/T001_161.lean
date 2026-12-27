/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_160
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Tactic

/-!
# Charge, action and zero-mode norm of the centred Euclidean fields

We integrate the curvature of the two potentials in Ai:2020ptm#EQ-20 over
Euclidean four-space with Lebesgue measure. For either symbol and every
positive size the pure gauge action is 8π²/g² at nonzero coupling. With
ε₁₂₃₄ = +1 the charge is +1 for the unbarred symbol and −1 for the barred
symbol. The contractions use ordered coordinate pairs, as in the Euclidean
action in `CPlimits.tex` L465–475.

For the printed two-by-two spinor in Ai:2020ptm#EQ-22 at positive size,
a fixed row or column contributes one half of the integrated squared norm. Summing over spin and
colour gives unit L² norm. As the size decreases to zero, integration against
a bounded continuous real test function tends to its value at the centre
multiplied by the corresponding total action, charge or squared norm.

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology BoundedContinuousFunction

namespace LeanHEP.Topics.StrongCP.Extensions.T001_161

/-- Centred Euclidean coordinates, with Lebesgue volume. -/
abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The unit-size radial profile with denominator exponent `k`. -/
def shape (k : ℕ) (x : E4) : ℝ := 1 / (1 + ‖x‖ ^ 2) ^ k

/-! ## Radial integration at unit size -/

def reciprocal (r : ℝ) : ℝ := (1 + r ^ 2)⁻¹

lemma reciprocal_hasDerivAt (r : ℝ) :
    HasDerivAt reciprocal (-(2 * r) / (1 + r ^ 2) ^ 2) r := by
  have h : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * r) r := by
    simpa using (((hasDerivAt_id r).pow 2).const_add 1)
  exact h.inv (by dsimp; positivity)

lemma reciprocal_tendsto : Tendsto reciprocal atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (n := 2) (by decide)))

lemma unit_ball_volume_real :
    volume.real (Metric.ball (0 : E4) 1) = Real.pi ^ 2 / 2 := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp [E4])]
  norm_num [Nat.factorial, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 / 2)]

lemma shape_of_primitive (k : ℕ) {g : ℝ → ℝ}
    (hd : ∀ r, HasDerivAt g (r ^ 3 * (1 / (1 + r ^ 2) ^ k)) r)
    (ht : Tendsto g atTop (𝓝 0)) :
    Integrable (shape k) ∧ (∫ x, shape k x) = 2 * Real.pi ^ 2 * (-g 0) := by
  let f (r : ℝ) : ℝ := 1 / (1 + r ^ 2) ^ k
  have hdim : Module.finrank ℝ E4 = 4 := by simp [E4]
  have hder : ∀ r ∈ Ici (0 : ℝ), HasDerivAt g (r ^ 3 * f r) r := fun r _ => hd r
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r ^ 3 * f r := by
    intro r (hr : 0 < r)
    dsimp [f]
    positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hder hpos ht
  have heq := integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos ht
  constructor
  · apply (integrable_fun_norm_addHaar (volume : Measure E4) (f := f)).mpr
    simpa [hdim, smul_eq_mul] using hint
  · change (∫ x : E4, f ‖x‖) = _
    rw [integral_fun_norm_addHaar, hdim, unit_ball_volume_real]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Nat.reduceSub, heq]
    ring

lemma shape_three_pair :
    Integrable (shape 3) ∧ (∫ x, shape 3 x) = Real.pi ^ 2 / 2 := by
  let g (r : ℝ) := reciprocal r ^ 2 / 4 - reciprocal r / 2
  have hd (r : ℝ) : HasDerivAt g (r ^ 3 * (1 / (1 + r ^ 2) ^ 3)) r := by
    have hu := reciprocal_hasDerivAt r
    apply (((hu.pow 2).div_const 4).sub (hu.div_const 2)).congr_deriv
    have h : 1 + r ^ 2 ≠ 0 := by positivity
    dsimp [reciprocal]
    field_simp [h]
    ring
  have ht : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (((reciprocal_tendsto.pow 2).div_const 4).sub
      (reciprocal_tendsto.div_const 2))
  obtain ⟨hi, hv⟩ := shape_of_primitive 3 hd ht
  refine ⟨hi, hv.trans ?_⟩
  norm_num [g, reciprocal]
  ring

lemma shape_four_pair :
    Integrable (shape 4) ∧ (∫ x, shape 4 x) = Real.pi ^ 2 / 6 := by
  let g (r : ℝ) := reciprocal r ^ 3 / 6 - reciprocal r ^ 2 / 4
  have hd (r : ℝ) : HasDerivAt g (r ^ 3 * (1 / (1 + r ^ 2) ^ 4)) r := by
    have hu := reciprocal_hasDerivAt r
    apply (((hu.pow 3).div_const 6).sub ((hu.pow 2).div_const 4)).congr_deriv
    have h : 1 + r ^ 2 ≠ 0 := by positivity
    dsimp [reciprocal]
    field_simp [h]
    ring
  have ht : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (((reciprocal_tendsto.pow 3).div_const 6).sub
      ((reciprocal_tendsto.pow 2).div_const 4))
  obtain ⟨hi, hv⟩ := shape_of_primitive 4 hd ht
  refine ⟨hi, hv.trans ?_⟩
  norm_num [g, reciprocal]
  ring

theorem shape_three_integrable : Integrable (shape 3) := shape_three_pair.1

theorem shape_four_integrable : Integrable (shape 4) := shape_four_pair.1

theorem integral_shape_three : (∫ x, shape 3 x) = Real.pi ^ 2 / 2 := shape_three_pair.2

theorem integral_shape_four : (∫ x, shape 4 x) = Real.pi ^ 2 / 6 := shape_four_pair.2

/-! ## Dilation and bounded continuous tests -/

/-- Rescaling a density in four Euclidean dimensions. -/
def dilate (ρ : ℝ) (f : E4 → ℝ) (x : E4) : ℝ :=
  (ρ ^ 4)⁻¹ * f (ρ⁻¹ • x)

theorem integrable_dilate {ρ : ℝ} (hρ : 0 < ρ) {f : E4 → ℝ} (hf : Integrable f) :
    Integrable (dilate ρ f) :=
  (hf.comp_smul (inv_ne_zero hρ.ne')).const_mul _

theorem integral_dilate {ρ : ℝ} (hρ : 0 < ρ) (f : E4 → ℝ) :
    (∫ x, dilate ρ f x) = ∫ x, f x := by
  unfold dilate
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume f hρ.le]
  rw [show Module.finrank ℝ E4 = 4 from finrank_euclideanSpace_fin, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'), one_mul]

theorem integrable_dilate_mul_test {ρ : ℝ} (hρ : 0 < ρ) {f : E4 → ℝ} (hf : Integrable f)
    (φ : E4 →ᵇ ℝ) : Integrable (fun x => dilate ρ f x * φ x) :=
  (integrable_dilate hρ hf).mul_bdd φ.continuous.aestronglyMeasurable
    (Eventually.of_forall φ.norm_coe_le_norm)

theorem integral_dilate_mul_test {ρ : ℝ} (hρ : 0 < ρ) (f : E4 → ℝ) (φ : E4 →ᵇ ℝ) :
    (∫ x, dilate ρ f x * φ x) = ∫ x, f x * φ (ρ • x) := by
  simpa only [dilate, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, mul_assoc] using
    integral_dilate hρ (fun x => f x * φ (ρ • x))

/-- The rescaled integrable density converges against each bounded continuous test function. -/
theorem tendsto_integral_dilate_mul_test {f : E4 → ℝ} (hf : Integrable f) (φ : E4 →ᵇ ℝ) :
    Tendsto (fun ρ => ∫ x, dilate ρ f x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ x, f x) * φ 0)) := by
  have hc : Tendsto (fun ρ : ℝ => ∫ x, f x * φ (ρ • x)) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ x, f x * φ 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * ‖φ‖)
    · apply Eventually.of_forall
      intro ρ
      have hs : Continuous (fun x : E4 => ρ • x) := continuous_const_smul ρ
      exact hf.aestronglyMeasurable.mul (φ.continuous.comp hs).aestronglyMeasurable
    · exact Eventually.of_forall fun ρ => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (norm_nonneg _)
    · exact hf.norm.mul_const _
    · apply Eventually.of_forall
      intro x
      have hs : Tendsto (fun ρ : ℝ => ρ • x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : Continuous (fun ρ : ℝ => ρ • x) := continuous_id.smul continuous_const
        simpa only [zero_smul] using
          (h.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi (0 : ℝ))).tendsto
      exact tendsto_const_nhds.mul (φ.continuous.continuousAt.tendsto.comp hs)
  rw [integral_mul_const] at hc
  apply hc.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  exact (integral_dilate_mul_test hρ f φ).symm

/-! ## Contractions of the curvature -/

open T001_160

/-- The colour and both Euclidean indices are summed over ordered components. -/
def fieldSquare (s : Bool) (ρ : ℝ) (x : E4) : ℝ :=
  ∑ a, ∑ i, ∑ j, curvature s 1 ρ x a i j ^ 2

/-- Contraction with the Hodge dual in the orientation ε₁₂₃₄ = +1. -/
def dualContraction (s : Bool) (ρ : ℝ) (x : E4) : ℝ :=
  ∑ a, ∑ i, ∑ j, curvature s 1 ρ x a i j * hodge (curvature s 1 ρ x a) i j

/-- Pure gauge contribution to the Euclidean action, in the convention of L467. -/
def actionDensity (s : Bool) (g ρ : ℝ) (x : E4) : ℝ :=
  fieldSquare s ρ x / (4 * g ^ 2)

/-- Charge per unit Euclidean four-volume in the centred field. -/
def chargeDensity (s : Bool) (ρ : ℝ) (x : E4) : ℝ :=
  dualContraction s ρ x / (32 * Real.pi ^ 2)

theorem symbol_sum_sq (s : Bool) :
    (∑ a, ∑ i, ∑ j, symbol s a i j ^ 2) = 12 := by
  cases s <;> norm_num [Fin.sum_univ_three, Fin.sum_univ_four, symbol, mixedSign, spatialEntry]

/-- The ordered contraction of the curvature computed from the potential. -/
theorem fieldSquare_radial (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    fieldSquare s ρ x = 192 * ρ ^ 4 / (ρ ^ 2 + ‖x‖ ^ 2) ^ 4 := by
  have hn : normSq x = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [fieldSquare, source_curvature s ρ hρ, mul_pow, ← Finset.mul_sum, symbol_sum_sq, hn]
  rw [add_comm (‖x‖ ^ 2)]
  have hd : 0 < ρ ^ 2 + ‖x‖ ^ 2 := by positivity
  field_simp [hd.ne']
  ring

theorem dualContraction_eq (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    dualContraction s ρ x = mixedSign s * fieldSquare s ρ x := by
  unfold dualContraction fieldSquare
  have hd (a : Fin 3) (i j : Fin 4) := source_duality s ρ hρ x a i j
  simp only [hd, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem dilate_shape_four {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    dilate ρ (shape 4) x = ρ ^ 4 / (ρ ^ 2 + ‖x‖ ^ 2) ^ 4 := by
  simp only [dilate, shape, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
  have he : 1 + (ρ⁻¹ * ‖x‖) ^ 2 = (ρ ^ 2 + ‖x‖ ^ 2) / ρ ^ 2 := by
    field_simp [hρ.ne']
  rw [he]
  have hd : 0 < ρ ^ 2 + ‖x‖ ^ 2 := by positivity
  field_simp [hρ.ne', hd.ne']

theorem fieldSquare_eq (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    fieldSquare s ρ x = 192 * dilate ρ (shape 4) x := by
  rw [fieldSquare_radial s hρ, dilate_shape_four hρ]
  ring

theorem actionDensity_eq (s : Bool) {g ρ : ℝ} (hg : g ≠ 0) (hρ : 0 < ρ) (x : E4) :
    actionDensity s g ρ x = (48 / g ^ 2) * dilate ρ (shape 4) x := by
  rw [actionDensity, fieldSquare_eq s hρ]
  field_simp [hg]
  ring

theorem chargeDensity_eq (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    chargeDensity s ρ x = (6 * mixedSign s / Real.pi ^ 2) * dilate ρ (shape 4) x := by
  rw [chargeDensity, dualContraction_eq s hρ, fieldSquare_eq s hρ]
  field_simp [Real.pi_ne_zero]
  ring

/-! ## Spin and colour contractions -/

/-- Entries of the antisymmetric tensor, with first row `(0, 1)`. -/
def epsEntry (i j : Fin 2) : ℝ :=
  if i = j then 0 else if i = 0 then 1 else -1

/-- Scalar factor in the two-index amplitude. -/
def modeScale (ρ : ℝ) (x : E4) : ℝ :=
  ρ / (Real.pi * (ρ ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ))

def modeEntry (ρ : ℝ) (x : E4) (i j : Fin 2) : ℝ :=
  epsEntry i j * modeScale ρ x

def entryDensity (ρ : ℝ) (x : E4) (i j : Fin 2) : ℝ :=
  modeEntry ρ x i j ^ 2

def rowDensity (ρ : ℝ) (x : E4) (i : Fin 2) : ℝ :=
  ∑ j : Fin 2, entryDensity ρ x i j

def colDensity (ρ : ℝ) (x : E4) (j : Fin 2) : ℝ :=
  ∑ i : Fin 2, entryDensity ρ x i j

def modeDensity (ρ : ℝ) (x : E4) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, entryDensity ρ x i j

theorem modeScale_sq {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    modeScale ρ x ^ 2 = (1 / Real.pi ^ 2) * dilate ρ (shape 3) x := by
  have hb : 0 < ρ ^ 2 + ‖x‖ ^ 2 := by positivity
  have hpow : ((ρ ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ)) ^ 2 = (ρ ^ 2 + ‖x‖ ^ 2) ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul hb.le]
    norm_num
  have hrad : 1 + ‖ρ⁻¹ • x‖ ^ 2 = (ρ ^ 2 + ‖x‖ ^ 2) / ρ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    field_simp [hρ.ne']
  unfold modeScale dilate shape
  rw [div_pow, mul_pow, hpow, hrad]
  field_simp [hρ.ne', hb.ne', Real.pi_ne_zero]

theorem entryDensity_same (ρ : ℝ) (x : E4) (i : Fin 2) :
    entryDensity ρ x i i = 0 := by
  simp [entryDensity, modeEntry, epsEntry]

theorem entryDensity_ne {ρ : ℝ} (hρ : 0 < ρ) (x : E4) {i j : Fin 2} (hij : i ≠ j) :
    entryDensity ρ x i j = (1 / Real.pi ^ 2) * dilate ρ (shape 3) x := by
  unfold entryDensity modeEntry epsEntry
  rw [ite_eq_right hij]
  split <;> simpa using modeScale_sq hρ x

theorem rowDensity_eq {ρ : ℝ} (hρ : 0 < ρ) (x : E4) (i : Fin 2) :
    rowDensity ρ x i = (1 / Real.pi ^ 2) * dilate ρ (shape 3) x := by
  fin_cases i <;> simp [rowDensity, Fin.sum_univ_two, entryDensity_same,
    entryDensity_ne hρ x (show (0 : Fin 2) ≠ 1 by decide),
    entryDensity_ne hρ x (show (1 : Fin 2) ≠ 0 by decide)]

theorem colDensity_eq {ρ : ℝ} (hρ : 0 < ρ) (x : E4) (j : Fin 2) :
    colDensity ρ x j = (1 / Real.pi ^ 2) * dilate ρ (shape 3) x := by
  fin_cases j <;> simp [colDensity, Fin.sum_univ_two, entryDensity_same,
    entryDensity_ne hρ x (show (0 : Fin 2) ≠ 1 by decide),
    entryDensity_ne hρ x (show (1 : Fin 2) ≠ 0 by decide)]

theorem modeDensity_eq {ρ : ℝ} (hρ : 0 < ρ) (x : E4) :
    modeDensity ρ x = (2 / Real.pi ^ 2) * dilate ρ (shape 3) x := by
  change (∑ i : Fin 2, rowDensity ρ x i) = _
  rw [Fin.sum_univ_two, rowDensity_eq hρ, rowDensity_eq hρ]
  ring

/-- The four real entries as one Euclidean vector. -/
def modeVector (ρ : ℝ) (x : E4) : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun ij => modeEntry ρ x ij.1 ij.2

theorem modeVector_norm_sq (ρ : ℝ) (x : E4) :
    ‖modeVector ρ x‖ ^ 2 = modeDensity ρ x := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem continuous_modeVector {ρ : ℝ} (hρ : 0 < ρ) : Continuous (modeVector ρ) := by
  have hb : Continuous fun x : E4 => ρ ^ 2 + ‖x‖ ^ 2 :=
    continuous_const.add (continuous_norm.pow 2)
  have hp := hb.rpow_const (p := (3 / 2 : ℝ)) (fun _ => Or.inr (by norm_num))
  have hs : Continuous (modeScale ρ) := by
    apply Continuous.div continuous_const (continuous_const.mul hp)
    intro x
    change Real.pi * (ρ ^ 2 + ‖x‖ ^ 2) ^ (3 / 2 : ℝ) ≠ 0
    positivity
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun _ => continuous_const.mul hs

theorem measurable_modeVector {ρ : ℝ} (hρ : 0 < ρ) : Measurable (modeVector ρ) :=
  (continuous_modeVector hρ).measurable

/-! ## Integrals over Euclidean four-space -/

theorem mass_of_profile {F f : E4 → ℝ} {c ρ : ℝ} (hρ : 0 < ρ)
    (hf : Integrable f) (h : ∀ x, F x = c * dilate ρ f x) :
    Integrable F ∧ (∫ x, F x) = c * ∫ x, f x := by
  rw [funext h]
  exact ⟨(integrable_dilate hρ hf).const_mul c, by rw [integral_const_mul, integral_dilate hρ]⟩

theorem fieldSquare_mass (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fieldSquare s ρ) ∧ (∫ x, fieldSquare s ρ x) = 32 * Real.pi ^ 2 := by
  obtain ⟨hi, hm⟩ := mass_of_profile hρ shape_four_integrable (fieldSquare_eq s hρ)
  exact ⟨hi, by rw [hm, integral_shape_four]; ring⟩

theorem dualContraction_mass (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (dualContraction s ρ) ∧
      (∫ x, dualContraction s ρ x) = mixedSign s * (32 * Real.pi ^ 2) := by
  rw [funext (dualContraction_eq s hρ)]
  obtain ⟨hi, hm⟩ := fieldSquare_mass s hρ
  exact ⟨hi.const_mul _, by rw [integral_const_mul, hm]⟩

/-- At positive size and nonzero coupling both symbols give the same finite pure gauge action. -/
theorem actionDensity_mass (s : Bool) {g ρ : ℝ} (hg : g ≠ 0) (hρ : 0 < ρ) :
    Integrable (actionDensity s g ρ) ∧
      (∫ x, actionDensity s g ρ x) = 8 * Real.pi ^ 2 / g ^ 2 := by
  obtain ⟨hi, hm⟩ := mass_of_profile hρ shape_four_integrable (actionDensity_eq s hg hρ)
  exact ⟨hi, by rw [hm, integral_shape_four]; ring⟩

/-- At positive size and orientation ε₁₂₃₄ = +1 the charge is +1 for η and −1 for the barred symbol. -/
theorem chargeDensity_mass (s : Bool) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (chargeDensity s ρ) ∧ (∫ x, chargeDensity s ρ x) = mixedSign s := by
  obtain ⟨hi, hm⟩ := mass_of_profile hρ shape_four_integrable (chargeDensity_eq s hρ)
  exact ⟨hi, by rw [hm, integral_shape_four]; field_simp [Real.pi_ne_zero]⟩

theorem modeDensity_mass {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (modeDensity ρ) ∧ (∫ x, modeDensity ρ x) = 1 := by
  obtain ⟨hi, hm⟩ := mass_of_profile hρ shape_three_integrable (modeDensity_eq hρ)
  exact ⟨hi, by rw [hm, integral_shape_three]; field_simp [Real.pi_ne_zero]⟩

theorem half_mass {F : E4 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ x, F x = (1 / Real.pi ^ 2) * dilate ρ (shape 3) x) :
    Integrable F ∧ (∫ x, F x) = 1 / 2 := by
  obtain ⟨hi, hm⟩ := mass_of_profile hρ shape_three_integrable h
  exact ⟨hi, by rw [hm, integral_shape_three]; field_simp [Real.pi_ne_zero]⟩

theorem rowDensity_mass {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 2) :
    Integrable (fun x => rowDensity ρ x i) ∧ (∫ x, rowDensity ρ x i) = 1 / 2 :=
  half_mass hρ fun x => rowDensity_eq hρ x i

theorem colDensity_mass {ρ : ℝ} (hρ : 0 < ρ) (j : Fin 2) :
    Integrable (fun x => colDensity ρ x j) ∧ (∫ x, colDensity ρ x j) = 1 / 2 :=
  half_mass hρ fun x => colDensity_eq hρ x j

theorem entryDensity_mass {ρ : ℝ} (hρ : 0 < ρ) (i j : Fin 2) :
    (∫ x, entryDensity ρ x i j) = if i = j then 0 else 1 / 2 := by
  by_cases hij : i = j
  · subst j
    simp [entryDensity_same]
  · simpa [hij] using (half_mass hρ fun x => entryDensity_ne hρ x hij).2
/-- For positive size the printed spinor belongs to L² with both finite indices retained. -/
theorem modeVector_memLp {ρ : ℝ} (hρ : 0 < ρ) : MemLp (modeVector ρ) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_modeVector hρ).aestronglyMeasurable).2
  simpa only [modeVector_norm_sq] using (modeDensity_mass hρ).1

theorem modeVector_L2_norm {ρ : ℝ} (hρ : 0 < ρ) :
    ‖(modeVector_memLp hρ).toLp (modeVector ρ)‖ = 1 := by
  rw [Lp.norm_toLp, (modeVector_memLp hρ).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num [modeVector_norm_sq, (modeDensity_mass hρ).2]

/-! ## Shrinking-size limits -/

theorem test_limit_of_profile {F : ℝ → E4 → ℝ} {f : E4 → ℝ} {c : ℝ}
    (hf : Integrable f) (h : ∀ ρ, 0 < ρ → ∀ x, F ρ x = c * dilate ρ f x)
    (φ : E4 →ᵇ ℝ) :
    Tendsto (fun ρ => ∫ x, F ρ x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 ((c * ∫ x, f x) * φ 0)) := by
  have ht := (tendsto_integral_dilate_mul_test hf φ).const_mul c
  rw [mul_assoc]
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  simp only [h ρ hρ, mul_assoc, integral_const_mul]

theorem tendsto_actionDensity (s : Bool) {g : ℝ} (hg : g ≠ 0) (φ : E4 →ᵇ ℝ) :
    Tendsto (fun ρ => ∫ x, actionDensity s g ρ x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 ((8 * Real.pi ^ 2 / g ^ 2) * φ 0)) := by
  have ht := test_limit_of_profile shape_four_integrable (fun _ hρ => actionDensity_eq s hg hρ) φ
  rw [integral_shape_four] at ht
  convert ht using 2
  ring

theorem tendsto_chargeDensity (s : Bool) (φ : E4 →ᵇ ℝ) :
    Tendsto (fun ρ => ∫ x, chargeDensity s ρ x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 (mixedSign s * φ 0)) := by
  have ht := test_limit_of_profile shape_four_integrable (fun _ hρ => chargeDensity_eq s hρ) φ
  rw [integral_shape_four] at ht
  convert ht using 2
  field_simp [Real.pi_ne_zero]

theorem tendsto_modeDensity (φ : E4 →ᵇ ℝ) :
    Tendsto (fun ρ => ∫ x, modeDensity ρ x * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) := by
  have ht := test_limit_of_profile shape_three_integrable (fun _ hρ => modeDensity_eq hρ) φ
  rw [integral_shape_three] at ht
  convert ht using 2
  field_simp [Real.pi_ne_zero]
/-- Integrated charge derived from the two potentials in the indicated source lines. -/
def charge_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-20"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_161.chargeDensity_mass"
  kind := .equation
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 500, lineEnd := 510,
              latexLabel := some "A:antiinstanton" }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

/-- Normalization of the Euclidean spinor at L593–598 (LaTeX label `eq:zeromodeanti`).
The source range records the full interval indexed by Ai:2020ptm#EQ-22. -/
def norm_provenance : LeanHEP.ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-22"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_161.modeVector_L2_norm"
  kind := .equation
  source := { inspireKey := "Ai:2020ptm", arxivEprint := "2001.07152v5",
              file := "CPlimits.tex", lineStart := 593, lineEnd := 629 }
  signedBy := { github := "arossia94", model := "gpt-6.2-astra", reasoningEffort := .ultra }

end LeanHEP.Topics.StrongCP.Extensions.T001_161
