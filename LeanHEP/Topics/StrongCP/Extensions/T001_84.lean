/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_77
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.Module

/-!
# A rotor crossing and the spectrum on the winding line

Two tests of the distinction between an energy, an eigenstate and a symmetry sector.
The parity question comes from Ai:2024cnp#CLAIM-07, `reply_to_recents.tex` L137–141.
The common phase question comes from Ai:2024vfa#CLAIM-02, `torus.tex` L462–466.
These are extensions of T001-77. Neither model includes the four-dimensional gauge-orbit
derivatives, the continuum domain or the argument identifying two angles.

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.RotorBand

open Complex WindingParity LatticeParity
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## The Peierls Hamiltonian on the full integer line -/

/-- Square summability is part of the state space. -/
abbrev Line : Type := ↥(lp (fun _ : ℤ => ℂ) 2)

lemma phase_norm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I a

/-- Translate by `d` sites in the argument and multiply by a constant phase. -/
def translate (d : ℤ) (a : ℝ) (f : Line) : Line :=
  ⟨fun n => phase a * f (n + d), by
    apply memℓp_gen
    simp only [norm_mul, phase_norm, one_mul]
    exact (Equiv.addRight d).summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩

lemma translate_apply (d : ℤ) (a : ℝ) (f : Line) (n : ℤ) :
    translate d a f n = phase a * f (n + d) := rfl

lemma translate_norm (d : ℤ) (a : ℝ) (f : Line) : ‖translate d a f‖ = ‖f‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) f]
  simp only [translate_apply, norm_mul, phase_norm, one_mul]
  exact congrArg (fun x : ℝ => x ^ (1 / (2 : ENNReal).toReal))
    ((Equiv.addRight d).tsum_eq (fun n => ‖f n‖ ^ (2 : ENNReal).toReal))

/-- The forward term in `hopL`. Its inverse is the backward term. -/
def step (a : ℝ) : Line ≃ₗᵢ[ℂ] Line where
  toFun := translate 1 a
  invFun := translate (-1) (-a)
  left_inv f := by
    apply lp.ext
    funext n
    simp [translate_apply, ← mul_assoc, ← phase_add]
  right_inv f := by
    apply lp.ext
    funext n
    simp [translate_apply, ← mul_assoc, ← phase_add]
  map_add' f g := by
    apply lp.ext
    funext n
    simp [translate_apply, mul_add]
  map_smul' c f := by
    apply lp.ext
    funext n
    simp [translate_apply, mul_left_comm]
  norm_map' := translate_norm 1 a

lemma step_apply (a : ℝ) (f : Line) (n : ℤ) :
    step a f n = phase a * f (n + 1) := rfl

lemma step_symm_apply (a : ℝ) (f : Line) (n : ℤ) :
    (step a).symm f n = phase (-a) * f (n - 1) := by
  rw [sub_eq_add_neg]
  rfl

/-- A bounded complex-linear endomorphism for every real on-site energy, hopping and phase. -/
def hopping (ε t a : ℝ) : Line →L[ℂ] Line :=
  algebraMap ℂ (Line →L[ℂ] Line) (ε : ℂ) - (t : ℂ) •
    ((step a).symm.toLinearIsometry.toContinuousLinearMap +
      (step a).toLinearIsometry.toContinuousLinearMap)

lemma hopping_apply (ε t a : ℝ) (f : Line) :
    hopping ε t a f = (ε : ℂ) • f - (t : ℂ) • ((step a).symm f + step a f) := rfl

/-- Exact agreement with the algebraic formula of T001-77, including both phases. -/
theorem hopping_eq_hopL (ε t a : ℝ) (f : Line) :
    ⇑(hopping ε t a f) = hopL ε t a f := by
  funext n
  simp only [hopping_apply, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, Pi.sub_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, step_apply, step_symm_apply, hopL]

theorem hopping_selfAdjoint (ε t a : ℝ) : IsSelfAdjoint (hopping ε t a) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change ⟪hopping ε t a f, g⟫_ℂ = ⟪f, hopping ε t a g⟫_ℂ
  simp only [hopping_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_add_left, inner_add_right, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]
  rw [add_comm ⟪f, step a g⟫_ℂ]

/-- The displacement from the on-site energy has norm at most twice the hopping magnitude. -/
lemma hopping_bound (ε t a : ℝ) :
    ‖-algebraMap ℂ (Line →L[ℂ] Line) (ε : ℂ) + hopping ε t a‖ ≤ 2 * |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  simp only [add_apply, neg_apply,
    ContinuousLinearMap.algebraMap_apply, hopping_apply, ← add_sub_assoc, neg_add_cancel,
    zero_sub, norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |t| * (‖(step a).symm f‖ + ‖step a f‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)
    _ = _ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring

/-- Reality and the norm estimate give the closed outer bound, also when `t = 0`. -/
theorem spectral_bound (ε t a : ℝ) {z : ℂ} (hz : z ∈ spectrum ℂ (hopping ε t a)) :
    ∃ E : ℝ, z = E ∧ |E - ε| ≤ 2 * |t| := by
  have he := (hopping_selfAdjoint ε t a).mem_spectrum_eq_re hz
  refine ⟨z.re, he, ?_⟩
  have h : (↑(z.re - ε) : ℂ) + ε ∈ spectrum ℂ (hopping ε t a) := by
    rwa [Complex.ofReal_sub, sub_add_cancel, ← he]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (spectrum.norm_le_norm_of_mem (spectrum.add_mem_iff.mp h)).trans (hopping_bound ε t a)

/-! ## The two half-lines

For a shift eigenvalue of unit modulus, the norm would be constant along the line.
Even if the recurrence fails at the origin it is constant on each of two infinite tails.
This rules out both an eigenvector and a preimage of a unit impulse. -/

lemma zero_on_ray (f : Line) (i : ℕ → ℤ) (hi : Function.Injective i)
    (h : ∀ k, ‖f (i (k + 1))‖ = ‖f (i k)‖) : f (i 0) = 0 := by
  have hc : ∀ k, ‖f (i k)‖ = ‖f (i 0)‖ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (h k).trans ih
  have hs := ((lp.memℓp f).summable (by norm_num)).comp_injective hi
  simp only [Function.comp_def, hc] at hs
  have hz := (summable_const_iff _).mp hs
  exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg _) (by norm_num)).mp hz)

/-- The only square-summable solution away from the single defect is zero. -/
lemma off_origin (a x : ℝ) (f : Line)
    (h : ∀ n : ℤ, n ≠ 0 → (step a f - phase x • f) n = 0) : f = 0 := by
  have he (n : ℤ) (hn : n ≠ 0) : ‖f (n + 1)‖ = ‖f n‖ := by
    have H : phase a * f (n + 1) - phase x * f n = 0 := h n hn
    simpa only [norm_mul, phase_norm, one_mul] using congrArg norm (sub_eq_zero.mp H)
  apply lp.ext
  funext n
  change f n = 0
  by_cases hn : n ≤ 0
  · simpa only [Nat.cast_zero, sub_zero] using
      zero_on_ray f (fun k => n - k) (by intro i j hij; dsimp only at hij; omega) (by
        intro k
        have h' := (he (n - (↑(k + 1 : ℕ) : ℤ)) (by omega)).symm
        rwa [show n - (↑(k + 1 : ℕ) : ℤ) + 1 = n - k by omega] at h')
  · simpa only [Nat.cast_zero, add_zero] using
      zero_on_ray f (fun k => n + k) (by intro i j hij; dsimp only at hij; omega) (by
        intro k
        simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc] using he (n + k) (by omega))

/-- The factor left after taking one first difference out of the spectral equation. -/
def remainder (t a x : ℝ) (f : Line) : Line :=
  (t : ℂ) • (f - phase (-x) • (step a).symm f)

/-- At energy `ε - 2t cos x`, factor the recursion without dividing by the separation
of the two roots. This includes `x = 0` and `x = π`. -/
lemma difference_factor (ε t a x : ℝ) (f : Line) :
    (↑(ε - 2 * t * Real.cos x) : ℂ) • f - hopping ε t a f =
      step a (remainder t a x f) - phase x • remainder t a x f := by
  have h : phase x * phase (-x) = 1 := by rw [← phase_add, add_neg_cancel, phase_zero]
  have hc : (↑(ε - 2 * t * Real.cos x) : ℂ) = ε - (t : ℂ) * (phase x + phase (-x)) := by
    rw [phase_add_phase_neg]
    push_cast
    ring
  rw [hc, hopping_apply, remainder, map_smul, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  rw [smul_comm (phase x) (t : ℂ), smul_sub (phase x), ← mul_smul, h, one_smul]
  module

/-- A nonzero source at the origin has no square-summable preimage at any band energy. -/
theorem not_surjective (ε t a x : ℝ) :
    ¬ Function.Surjective (fun f : Line =>
      (↑(ε - 2 * t * Real.cos x) : ℂ) • f - hopping ε t a f) := by
  let δ : Line := lp.single 2 (0 : ℤ) (1 : ℂ)
  intro hs
  obtain ⟨f, hf⟩ := hs δ
  dsimp only at hf
  rw [difference_factor] at hf
  have h := off_origin a x (remainder t a x f) (by
    intro n hn
    rw [hf]
    exact lp.single_apply_ne _ _ _ hn)
  rw [h, map_zero, smul_zero, sub_zero] at hf
  have h0 := congrArg (fun g : Line => g 0) hf
  exact zero_ne_one (α := ℂ) (h0.trans (lp.single_apply_self _ _ _))

/-- For nonzero hopping both factors have trivial kernel. -/
theorem band_kernel (ε t a x : ℝ) (ht : t ≠ 0) (f : Line)
    (hf : (↑(ε - 2 * t * Real.cos x) : ℂ) • f - hopping ε t a f = 0) : f = 0 := by
  rw [difference_factor] at hf
  have h := off_origin a x (remainder t a x f) (by intro n _; rw [hf]; rfl)
  have he := (smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr ht)
  have h' := congrArg (step a) (sub_eq_zero.mp he)
  rw [map_smul, LinearIsometryEquiv.apply_symm_apply] at h'
  exact off_origin a (-x) f (by intro n _; rw [h', sub_self]; rfl)

/-! ## Exact spectral classification -/

/-- The cosine parametrization covers the entire interval, for either sign of `t`. -/
lemma angle_of_bound {ε t E : ℝ} (h : |E - ε| ≤ 2 * |t|) :
    ∃ x : ℝ, E = ε - 2 * t * Real.cos x := by
  by_cases ht : t = 0
  · subst t
    simp only [abs_zero, mul_zero, abs_nonpos_iff, sub_eq_zero] at h
    exact ⟨0, by simp [h]⟩
  have hc : |(ε - E) / (2 * t)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    exact (div_le_one (by positivity)).mpr h
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  refine ⟨Real.arccos ((ε - E) / (2 * t)), ?_⟩
  rw [Real.cos_arccos hl hu, mul_div_cancel₀ _ (by positivity)]
  ring

/-- The complex spectrum is exactly the real closed band, including the flat case. -/
theorem hopping_spectrum (ε t a : ℝ) :
    spectrum ℂ (hopping ε t a) =
      Complex.ofReal '' Set.Icc (ε - 2 * |t|) (ε + 2 * |t|) := by
  ext z
  constructor
  · intro hz
    obtain ⟨E, rfl, h⟩ := spectral_bound ε t a hz
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact ⟨E, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨E, ⟨hl, hu⟩, rfl⟩
    obtain ⟨x, rfl⟩ := angle_of_bound (ε := ε) (t := t) (E := E)
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
    exact fun hb => not_surjective ε t a x hb.2

/-- No normalizable eigenstate at any complex energy when `t ≠ 0`. -/
theorem no_eigenvector (ε t a : ℝ) (ht : t ≠ 0) (z : ℂ) (f : Line)
    (hf : hopping ε t a f = z • f) : f = 0 := by
  by_contra hn
  have hz : z ∈ spectrum ℂ (hopping ε t a) := by
    rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
    intro hb
    apply hn
    apply hb.1
    rw [map_zero]
    exact sub_eq_zero.mpr hf.symm
  obtain ⟨E, rfl, h⟩ := spectral_bound ε t a hz
  obtain ⟨x, rfl⟩ := angle_of_bound h
  exact hn (band_kernel ε t a x ht f (sub_eq_zero.mpr hf.symm))

/-- The range at a band energy is dense but proper when `t ≠ 0`.
Here continuous spectrum means injectivity with dense, nonsurjective range. -/
theorem continuous_band (ε t a : ℝ) (ht : t ≠ 0) (z : ℂ)
    (hz : z ∈ spectrum ℂ (hopping ε t a)) :
    let D := algebraMap ℂ (Line →L[ℂ] Line) z - hopping ε t a
    Function.Injective D ∧ D.range.topologicalClosure = ⊤ ∧ ¬ Function.Surjective D := by
  obtain ⟨E, rfl, h⟩ := spectral_bound ε t a hz
  obtain ⟨x, rfl⟩ := angle_of_bound h
  intro D
  have hk : D.toLinearMap.ker = ⊥ := LinearMap.ker_eq_bot'.mpr (band_kernel ε t a x ht)
  refine ⟨LinearMap.ker_eq_bot.mp hk, ?_, not_surjective ε t a x⟩
  have hs : D.toLinearMap.IsSymmetric := by
    have hc : (algebraMap ℂ (Line →L[ℂ] Line) (↑(ε - 2 * t * Real.cos x) : ℂ)).toLinearMap.IsSymmetric := by
      intro f g
      simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.algebraMap_apply, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
    exact hc.sub (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hopping_selfAdjoint ε t a))
  exact Submodule.topologicalClosure_eq_top_iff.mpr (hs.orthogonal_range.trans hk)

/-- At zero hopping every nonzero vector is an eigenvector at the on-site energy. -/
theorem flat_band (ε a : ℝ) (f : Line) : hopping ε 0 a f = (ε : ℂ) • f := by
  simp only [hopping_apply, Complex.ofReal_zero, zero_smul, sub_zero]

/-- A common translation phase on the line leaves only the zero state, independently
of the energy or hopping. This is the `shiftL` condition used in `sector_iff`. -/
theorem no_shift_sector (b : ℝ) (f : Line) (h : shiftL f = phase b • (⇑f : ℤ → ℂ)) :
    f = 0 := by
  apply off_origin 0 (-b)
  intro n _
  have hn : f (n + 1 - 1) = phase b * f (n + 1) := congrFun h (n + 1)
  rw [add_sub_cancel_right] at hn
  change phase 0 * f (n + 1) - phase (-b) * f n = 0
  rw [hn, ← mul_assoc, ← phase_add, neg_add_cancel, sub_self]

/-- At each finite-ring momentum, the same dispersion value lies in the line spectrum.
The ring has an eigenvector there. For nonzero hopping the line does not. -/
theorem ring_vs_line (ε t a : ℝ) (ht : t ≠ 0) {M : ℕ} [NeZero M] (k : ZMod M) :
    let E : ℂ := disp ε t a (ringAngle k)
    waveR k ≠ 0 ∧ hopR M ε t a (waveR k) = E • waveR k ∧
      E ∈ spectrum ℂ (hopping ε t a) ∧ ∀ f : Line, hopping ε t a f = E • f → f = 0 := by
  intro E
  refine ⟨waveR_ne_zero k, hopR_waveR ε t a k, ?_, no_eigenvector ε t a ht E⟩
  rw [spectrum.mem_iff, ContinuousLinearMap.isUnit_iff_bijective]
  exact fun hb => not_surjective ε t a (ringAngle k - a) hb.2

/-! ## Rotor truncated to modes 0 and 1

Use kinetic energies `(n - θ/(2π))²` and the off-diagonal Fourier coefficient `V/2`
of `V cos φ`. This is a fixed two-mode compression near half flux. No periodicity of
this truncation or estimate on the omitted modes is assumed. The reflection exchanges
the two modes and sends `θ` to `2π - θ`. -/

/-- Flux in units of one period. -/
def flux (θ : ℝ) : ℝ := θ / (2 * Real.pi)

/-- Two neighbouring angular momentum modes. -/
def rotor (θ V : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(↑(flux θ) : ℂ) ^ 2, (V : ℂ) / 2; (V : ℂ) / 2, (1 - (flux θ : ℂ)) ^ 2]

/-- Reflection about half flux. -/
def parity : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem rotor_hermitian (θ V : ℝ) : (rotor θ V).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotor]

theorem parity_involution : parity * parity = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [parity, Matrix.mul_apply, Fin.sum_univ_two]

lemma flux_pi : flux Real.pi = 1 / 2 := by
  unfold flux
  field_simp [Real.pi_ne_zero]

theorem reflected (θ V : ℝ) :
    parity * rotor θ V = rotor (2 * Real.pi - θ) V * parity := by
  have h : flux (2 * Real.pi - θ) = 1 - flux θ := by
    unfold flux
    field_simp [Real.pi_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [parity, rotor, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem parity_at_pi (V : ℝ) :
    parity * rotor Real.pi V = rotor Real.pi V * parity := by
  simpa only [two_mul, add_sub_cancel_right] using reflected Real.pi V

/-- Average of the two diagonal energies. -/
def center (θ : ℝ) : ℝ := ((flux θ) ^ 2 + (1 - flux θ) ^ 2) / 2

/-- Level separation. -/
def gap (θ V : ℝ) : ℝ := Real.sqrt ((2 * flux θ - 1) ^ 2 + V ^ 2)

/-- The lower and upper levels exhaust the spectrum, with a possible coincidence. -/
theorem rotor_spectrum (θ V : ℝ) :
    spectrum ℂ (rotor θ V) =
      {(↑(center θ - gap θ V / 2) : ℂ), ↑(center θ + gap θ V / 2)} := by
  have hg : (↑(gap θ V) : ℂ) ^ 2 = (2 * (flux θ : ℂ) - 1) ^ 2 + (V : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (2 * flux θ - 1) ^ 2 + V ^ 2 by positivity)
  ext z
  have hd : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - rotor θ V).det =
      (z - ↑(center θ - gap θ V / 2)) * (z - ↑(center θ + gap θ V / 2)) := by
    simp [Matrix.det_fin_two, Matrix.algebraMap_eq_diagonal, rotor, center]
    linear_combination hg / 4
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, hd]
  rw [isUnit_iff_ne_zero, not_ne_iff, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  rfl

/-- The gap vanishes only at the free crossing. -/
theorem crossing_iff (θ V : ℝ) : gap θ V = 0 ↔ θ = Real.pi ∧ V = 0 := by
  constructor
  · intro h
    have hg := Real.sq_sqrt (show 0 ≤ (2 * flux θ - 1) ^ 2 + V ^ 2 by positivity)
    rw [← gap, h] at hg
    have hv : V = 0 := by nlinarith [sq_nonneg (2 * flux θ - 1)]
    have hx : 2 * flux θ - 1 = 0 := by nlinarith [sq_nonneg V]
    have he : flux θ = flux Real.pi := by rw [flux_pi]; linarith
    exact ⟨(div_left_inj₀ (by positivity : 2 * Real.pi ≠ 0)).mp he, hv⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [gap, flux_pi]

/-- Half flux realizes the minimum gap `|V|`. -/
theorem minimum_gap (θ V : ℝ) : gap Real.pi V = |V| ∧ |V| ≤ gap θ V := by
  constructor
  · norm_num [gap, flux_pi, Real.sqrt_sq_eq_abs]
  · rw [← Real.sqrt_sq_eq_abs V]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- With no potential the two coordinate levels cross in opposite order. -/
theorem free_crossing (θ : ℝ) :
    let x := flux θ
    spectrum ℂ (rotor θ 0) = {Complex.ofReal (x ^ 2), Complex.ofReal ((1 - x) ^ 2)} ∧
    (x ^ 2 < (1 - x) ^ 2 ↔ θ < Real.pi) ∧
    ((1 - x) ^ 2 < x ^ 2 ↔ Real.pi < θ) := by
  intro x
  have hp : 0 < 2 * Real.pi := by positivity
  have hl : x < 1 / 2 ↔ θ < Real.pi := by
    change flux θ < _ ↔ _
    rw [← flux_pi]
    exact div_lt_div_iff_of_pos_right hp
  have hu : 1 / 2 < x ↔ Real.pi < θ := by
    change _ < flux θ ↔ _
    rw [← flux_pi]
    exact div_lt_div_iff_of_pos_right hp
  refine ⟨?_, by rw [← hl]; constructor <;> intro h <;> nlinarith,
    by rw [← hu]; constructor <;> intro h <;> nlinarith⟩
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff]
  simp [Matrix.det_fin_two, Matrix.algebraMap_eq_diagonal, rotor, x, mul_eq_zero, sub_eq_zero]

/-- At the crossing the Hamiltonian acts as 1/4 times the identity on ℂ².
Reflection exchanges the coordinate vectors, so this energy eigenspace contains
vectors without definite parity. -/
theorem free_doublet :
    (∀ u : Fin 2 → ℂ, (rotor Real.pi 0).mulVec u = (1 / 4 : ℂ) • u) ∧
    parity.mulVec ![1, 0] = ![0, 1] ∧ parity.mulVec ![0, 1] = ![1, 0] ∧
    ¬ ∃ c : ℂ, parity.mulVec ![1, 0] = c • ![1, 0] := by
  have h₀ : parity.mulVec ![1, 0] = ![0, 1] := by
    ext i
    fin_cases i <;> simp [parity, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, h₀, ?_, ?_⟩
  · intro u
    funext i
    fin_cases i <;> norm_num [rotor, flux_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · funext i
    fin_cases i <;> simp [parity, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rintro ⟨c, hc⟩
    rw [h₀] at hc
    simpa using congrFun hc 1

/-- At half flux the symmetric line has energy 1/4 + V/2 and the antisymmetric
line has energy 1/4 − V/2. For nonzero V each equation cuts out exactly that line. -/
theorem parity_lines (V : ℝ) (hV : V ≠ 0) (u : Fin 2 → ℂ) :
    ((rotor Real.pi V).mulVec u = (1 / 4 + (V : ℂ) / 2) • u ↔ u 1 = u 0) ∧
    ((rotor Real.pi V).mulVec u = (1 / 4 - (V : ℂ) / 2) • u ↔ u 1 = -u 0) := by
  have hv := Complex.ofReal_ne_zero.mpr hV
  constructor
  · constructor
    · intro h
      have hh := congrFun h 0
      simp [rotor, flux_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hh
      apply mul_left_cancel₀ hv
      linear_combination 2 * hh
    · intro h
      funext i
      fin_cases i <;> simp [rotor, flux_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h] <;> ring
  · constructor
    · intro h
      have hh := congrFun h 0
      simp [rotor, flux_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hh
      apply mul_left_cancel₀ hv
      linear_combination 2 * hh
    · intro h
      funext i
      fin_cases i <;> simp [rotor, flux_pi, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h] <;> ring

/-- For either sign of nonzero V, identify the lower level, the gap to the other
level, and all vectors in the lower line, including their parity. -/
theorem ground_parity (V : ℝ) (hV : V ≠ 0) :
    let E := 1 / 4 - |V| / 2
    let s : ℂ := if V < 0 then 1 else -1
    spectrum ℂ (rotor Real.pi V) = {(E : ℂ), ↑(E + |V|)} ∧ E < E + |V| ∧
    ∀ u : Fin 2 → ℂ, (rotor Real.pi V).mulVec u = (E : ℂ) • u ↔
      u 1 = s * u 0 ∧ parity.mulVec u = s • u := by
  intro E s
  refine ⟨?_, lt_add_of_pos_right E (abs_pos.mpr hV), ?_⟩
  · have hc : center Real.pi = 1 / 4 := by norm_num [center, flux_pi]
    rw [rotor_spectrum, hc, (minimum_gap Real.pi V).1]
    rw [show (1 : ℝ) / 4 + |V| / 2 = E + |V| by unfold E; ring]
  · intro u
    rcases lt_or_gt_of_ne hV with h | h
    · have he : (E : ℂ) = 1 / 4 + (V : ℂ) / 2 := by
        unfold E
        rw [abs_of_neg h]
        push_cast
        ring
      rw [he, (parity_lines V hV u).1]
      simp only [s, ite_eq_left h, one_mul, one_smul]
      refine ⟨fun hu => ⟨hu, ?_⟩, And.left⟩
      funext i
      fin_cases i <;> simp [parity, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu]
    · have he : (E : ℂ) = 1 / 4 - (V : ℂ) / 2 := by
        unfold E
        rw [abs_of_pos h]
        push_cast
        rfl
      rw [he, (parity_lines V hV u).2]
      simp only [s, ite_eq_right (not_lt.mpr h.le), neg_one_mul, neg_smul, one_smul]
      refine ⟨fun hu => ⟨hu, ?_⟩, And.left⟩
      funext i
      fin_cases i <;> simp [parity, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu]

/-! Both the free and the split doublet commute with the same parity at π.
The free crossing depends on vanishing mixing. Parity alone permits the splitting.
A pair of exchanged ground states in this finite space does not establish spontaneous
symmetry breaking in a limiting theory. On the infinite line one must distinguish the
plane-wave dispersion from an eigenvalue on the Hilbert space, even at a band edge. -/

/-- Parity test for Ai:2024cnp#CLAIM-07, `reply_to_recents.tex` L137–141.
Only the matrix model enters the proof. -/
def rotor_provenance : ProvenanceRecord where
  registryId := "Ai:2024cnp#CLAIM-07"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorBand.ground_parity"
  kind := .extension
  source := {
    inspireKey := "Ai:2024cnp"
    arxivEprint := "2404.16026v2"
    file := "reply_to_recents.tex"
    lineStart := 137
    lineEnd := 141
  }
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

/-- Phase-sector test for Ai:2024vfa#CLAIM-02, `torus.tex` L462–466.
The restriction to ℓ² concerns the discrete analogue of a common phase. -/
def sector_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#CLAIM-02"
  leanDecl := "LeanHEP.Topics.StrongCP.RotorBand.no_shift_sector"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 462
    lineEnd := 466
    latexLabel := some "product:function:phase2"
  }
  signedBy := {
    github := "philip-soerensen-physics"
    model := "GPT-6.3-Astra"
    reasoningEffort := .max
  }

/-- The spectral counterpart of the algebraic winding-line test. -/
def band_provenance : ProvenanceRecord :=
  { sector_provenance with leanDecl := "LeanHEP.Topics.StrongCP.RotorBand.hopping_spectrum" }

end

end LeanHEP.Topics.StrongCP.RotorBand
