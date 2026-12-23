/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_95
import LeanHEP.Topics.StrongCP.Extensions.T001_97
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Real time contours, Gaussian pairings and finite spectral kernels

Ai:2020ptm (arXiv:2001.07152v5), CPlimits.tex L475–487, L528–562, L812–884.
Signed by @philip-soerensen-physics | model: GPT-6.3-Astra | effort: ultra.

The real angle v rotates the time coordinate by c = i exp(−iv).
The calculations below concern symbols, one-dimensional polynomial Gaussian
packets and a finite span of modes. Completeness in a gauge background and
a prescription for propagator poles lie outside these models.
-/

namespace LeanHEP.Topics.StrongCP.Extensions.T001_106
noncomputable section

section Matrices

open Complex T001_97 T001_95
open scoped Matrix

/-! ### Contour and Clifford algebra (Ai:2020ptm, CPlimits.tex L478–487, L540, L816–822) -/

/-- The time substitution is `x₄ = contour v * t`, with spatial coordinates fixed. -/
def contour (v : ℝ) : ℂ := Complex.I * Complex.exp (-(v : ℂ) * Complex.I)

theorem norm_contour (v : ℝ) : ‖contour v‖ = 1 := by
  simp [contour, Complex.norm_exp]

theorem contour_ne_zero (v : ℝ) : contour v ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_contour]; exact one_ne_zero)

theorem contour_zero : contour 0 = Complex.I := by simp [contour]

theorem contour_pi_div_two : contour (Real.pi / 2) = 1 := by
  rw [contour, neg_mul, Complex.exp_neg]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I, mul_inv_cancel₀ Complex.I_ne_zero]

theorem inv_contour (v : ℝ) : (contour v)⁻¹ = -I * Complex.exp ((v : ℂ) * I) := by
  rw [contour, neg_mul, Complex.exp_neg, mul_inv, Complex.inv_I, inv_inv]

theorem contour_sq (v : ℝ) : contour v ^ 2 = -Complex.exp (-(2 * (v : ℂ)) * I) := by
  rw [contour, mul_pow, I_sq, neg_one_mul, sq, ← Complex.exp_add]
  congr 2
  ring

/-- The basis change of T001-97 in the inverse direction. -/
def sourceGamma : MinkowskiGamma (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  g μ := (weylBlockDiag I)ᴴ * weylGamma.g μ * weylBlockDiag I
  anticomm := by
    intro μ ν
    let U := weylBlockDiag I
    have hu : U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
      simp [U, weylBlockDiag, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
        smul_smul, I_mul_I, Matrix.fromBlocks_one]
    have transport (A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
        Uᴴ * A * U * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
      rw [← mul_assoc, ← mul_assoc, mul_assoc (Uᴴ * A), hu.1, mul_one, mul_assoc Uᴴ A B]
    rw [transport, transport, ← add_mul, ← mul_add, weylGamma.anticomm,
      mul_smul_comm, mul_one, smul_mul_assoc, hu.2]

/-- The Euclidean matrices and chirality are exactly those of L478–487 in this basis. -/
theorem sourceGamma_basis :
    sourceGamma.gE = sourceWeylE ∧
    sourceGamma.g5 = Matrix.fromBlocks (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 1 := by
  let U := weylBlockDiag I
  have hu : Uᴴ * U = 1 := by
    simp [U, weylBlockDiag, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      smul_smul, I_mul_I, Matrix.fromBlocks_one]
  have hE : sourceGamma.gE = sourceWeylE := by
    funext j
    calc
      sourceGamma.gE j = Uᴴ * weylGamma.gE j * U := by
        fin_cases j <;> simp [MinkowskiGamma.gE, sourceGamma, U]
      _ = sourceWeylE j := by
        have h : weylGamma.gE j = U * sourceWeylE j * Uᴴ :=
          ((sourceWeylE_rephase_iff I).2 rfl j).symm
        rw [h, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, hu, mul_one]
  refine ⟨hE, ?_⟩
  rw [← (gammaE_prod_eq_neg_g5 sourceGamma).2, hE, sourceWeylE_products.2,
    weyl_gammaE_sign_witness.1]

section Symbols

variable {R : Type*} [Ring R] [Algebra ℂ R] (G : MinkowskiGamma R)

/-- Scale just the time component. We put time first, even for Euclidean symbols. -/
def timeFactor (z : ℂ) (μ : Fin 4) : ℂ := if μ = 0 then z else 1

/-- Rotated matrices carry an upper index. -/
def gammaUp (v : ℝ) (μ : Fin 4) : R := timeFactor (Complex.exp (v * I)) μ • G.g μ

/-- The contravariant metric displayed at L822. -/
def metricUp (v : ℝ) (μ ν : Fin 4) : ℂ :=
  if μ = ν then (if μ = 0 then Complex.exp (2 * v * I) else -1) else 0

/-- For the ordinary anticommutator the right side at L822 needs a factor of two. -/
theorem rotated_clifford (v : ℝ) (μ ν : Fin 4) :
    gammaUp G v μ * gammaUp G v ν + gammaUp G v ν * gammaUp G v μ =
      (2 * metricUp v μ ν) • (1 : R) := by
  unfold gammaUp
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (timeFactor _ ν) (timeFactor _ μ),
    ← smul_add, G.anticomm, smul_smul]
  congr 1
  by_cases h : μ = ν
  · subst ν
    by_cases h0 : μ = 0
    · simp [T001_97.eta, metricUp, timeFactor, h0, ← Complex.exp_add, two_mul, add_mul, mul_two]
    · simp [T001_97.eta, metricUp, timeFactor, h0]
  · simp [T001_97.eta, metricUp, h]

theorem printed_clifford_fails [Nontrivial R] (v : ℝ) :
    gammaUp G v 1 * gammaUp G v 1 + gammaUp G v 1 * gammaUp G v 1 ≠
      metricUp v 1 1 • (1 : R) := by
  rw [rotated_clifford, two_mul, add_smul]
  simp [metricUp]

/-- Time-first ordering of T001-97's Euclidean matrices. -/
def gammaTimeFirst (μ : Fin 4) : R := G.gE (μ - 1)

/-- Pullback of a covector, used for both ∂ and A. In L819 the displayed
components must be read as lower components to enter the contraction at L814. -/
def pullLower (v : ℝ) (d : Fin 4 → ℂ) : Fin 4 → ℂ := fun μ => timeFactor (contour v) μ * d μ

theorem raised_components (v : ℝ) (A : Fin 4 → ℂ) :
    metricUp v 0 0 * pullLower v A 0 = I * Complex.exp (v * I) * A 0 ∧
    ∀ j : Fin 4, j ≠ 0 → metricUp v j j * pullLower v A j = -A j := by
  constructor
  · simp only [metricUp, pullLower, timeFactor, ite_true, contour]
    rw [← mul_assoc, ← mul_assoc, mul_comm _ I, mul_assoc I, ← Complex.exp_add]
    ring_nf
  · intro j hj
    simp [metricUp, pullLower, timeFactor, hj]

/-- For a complex differentiable f at ct, the chain rule gives the lower time factor. -/
theorem time_derivative (v : ℝ) (t : ℂ) {f : ℂ → ℂ} {d : ℂ}
    (h : HasDerivAt f d (contour v * t)) :
    HasDerivAt (fun s => f (contour v * s)) (contour v * d) t := by
  simpa [Function.comp_def, mul_comm d] using
    h.comp t ((hasDerivAt_id' t).const_mul (contour v))

/-- Lower covariant-derivative symbols paired with upper matrices. -/
def diracSymbol (Γ : Fin 4 → R) (d A : Fin 4 → ℂ) : R :=
  ∑ μ, (d μ - I * A μ) • Γ μ

theorem gamma_factor (v : ℝ) (μ : Fin 4) :
    I • (timeFactor (contour v) μ • gammaUp G v μ) = -gammaTimeFirst G μ := by
  have hc : I * (contour v * Complex.exp (v * I)) = -1 := by
    rw [contour, mul_assoc, neg_mul, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _),
      mul_one, I_mul_I]
  fin_cases μ <;>
    simp [timeFactor, gammaUp, gammaTimeFirst, show (-1 : Fin 4) = 3 by decide, MinkowskiGamma.gE, smul_smul, hc]

theorem symbol_scale (v : ℝ) (d A : Fin 4 → ℂ) :
    I • diracSymbol (gammaUp G v) (pullLower v d) (pullLower v A) =
      -diracSymbol (gammaTimeFirst G) d A := by
  unfold diracSymbol
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  have h : pullLower v d μ - I * pullLower v A μ =
      (d μ - I * A μ) * timeFactor (contour v) μ := by unfold pullLower; ring
  rw [h, mul_smul, smul_comm I, gamma_factor, smul_neg]

/-- L812–814 at every real angle, evaluated on jets at x₄ = c t.
The chiral mass is unchanged. No differential operator domain is assumed. -/
theorem operator_map (v : ℝ) (t m α : ℂ) (d A : ℂ → Fin 4 → ℂ) :
    I • diracSymbol (gammaUp G v) (pullLower v (d (contour v * t)))
        (pullLower v (A (contour v * t))) - m • G.expIG5 α =
      -diracSymbol (gammaTimeFirst G) (d (contour v * t)) (A (contour v * t)) -
        m • G.expIG5 α := by
  rw [symbol_scale]

theorem pullLower_zero (d : Fin 4 → ℂ) :
    pullLower 0 d = fun μ => timeFactor I μ * d μ := by
  funext μ
  rw [pullLower, contour_zero]

theorem pullLower_pi_div_two (d : Fin 4 → ℂ) :
    pullLower (Real.pi / 2) d = d := by
  funext μ
  simp [pullLower, timeFactor, contour_pi_div_two]

/-- At v = 0, x₄ = i t and both lower time components acquire i (L528–561). -/
theorem operator_zero (t m α : ℂ) (d A : ℂ → Fin 4 → ℂ) :
    I • diracSymbol G.g (fun μ => timeFactor I μ * d (I * t) μ)
        (fun μ => timeFactor I μ * A (I * t) μ) - m • G.expIG5 α =
      -diracSymbol (gammaTimeFirst G) (d (I * t)) (A (I * t)) - m • G.expIG5 α := by
  have h : gammaUp G 0 = G.g := by funext μ; simp [gammaUp, timeFactor]
  simpa only [h, pullLower_zero, contour_zero] using operator_map G 0 t m α d A

/-- At v = π/2, x₄ = t, γ^{vμ} = i γᴱ and all lower components are unchanged. -/
theorem operator_pi_div_two (t m α : ℂ) (d A : ℂ → Fin 4 → ℂ) :
    gammaUp G (Real.pi / 2) = (fun μ => I • gammaTimeFirst G μ) ∧
    I • diracSymbol (gammaUp G (Real.pi / 2)) (d t) (A t) - m • G.expIG5 α =
      -diracSymbol (gammaTimeFirst G) (d t) (A t) - m • G.expIG5 α := by
  constructor
  · funext μ
    fin_cases μ <;>
      simp [gammaUp, timeFactor, gammaTimeFirst, show (-1 : Fin 4) = 3 by decide, MinkowskiGamma.gE,
        Complex.exp_pi_div_two_mul_I, smul_smul, I_mul_I]
  · simpa only [pullLower_pi_div_two, contour_pi_div_two, one_mul] using
      operator_map G (Real.pi / 2) t m α d A

end Symbols

/-! ### Free paired block (Ai:2020ptm, CPlimits.tex L832–835)

Here `k` labels the Fourier phase `k t` of the real parameter, `r` is the
spatial momentum norm, and `a,b` are the two real mass components of T001-95.
No metric is used to raise the Fourier label at L834. -/

/-- Euclidean momentum after matching the two Fourier phases. -/
def momentum (v k : ℝ) : ℂ := (contour v)⁻¹ * k

theorem momentum_phase (v k : ℝ) (t : ℂ) :
    momentum v k = -I * Complex.exp (v * I) * k ∧
    momentum v k * (contour v * t) = k * t ∧
    momentum 0 k = -I * k ∧ momentum (Real.pi / 2) k = k := by
  refine ⟨by rw [momentum, inv_contour], ?_, ?_, ?_⟩
  · rw [momentum, mul_comm _ (k : ℂ), mul_assoc, ← mul_assoc _ (contour v),
      inv_mul_cancel₀ (contour_ne_zero v), one_mul]
  · simp [momentum, contour_zero, inv_I]
  · simp [momentum, contour_pi_div_two]

/-- Polynomial extension of the paired Euclidean block to complex frequency. -/
def blockC (ω : ℂ) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![I * ω + a, I * b; I * b, -I * ω + a]

/-- Pointwise labels using T001-95's principal square root. -/
def xiC (ω : ℂ) (a b : ℝ) (plus : Bool) : ℂ :=
  let μ := csqrt ((I * ω) ^ 2 - (b : ℂ) ^ 2)
  if plus then a + μ else a - μ

theorem real_block (ω a b : ℝ) :
    blockC ω a b = blockA ω a b ∧ xiC ω a b = xiE ω a b := ⟨rfl, rfl⟩

/-- The radicand, a quarter of the discriminant of the characteristic polynomial. -/
def radicand (v k r b : ℝ) : ℂ :=
  Complex.exp (2 * v * I) * (k : ℂ) ^ 2 - ((r ^ 2 + b ^ 2 : ℝ) : ℂ)

/-- Only the square of the frequency enters the spectrum. In particular either
square root gives the same answer, even when the frequency vanishes. -/
theorem continued_radicand {v k r : ℝ} {ω : ℂ} (b : ℝ)
    (hω : ω ^ 2 = (r : ℂ) ^ 2 + momentum v k ^ 2) :
    (I * ω) ^ 2 - (b : ℂ) ^ 2 = radicand v k r b := by
  rw [mul_pow, I_sq, hω, momentum, inv_contour, mul_pow, mul_pow, neg_sq, I_sq,
    sq (Complex.exp _), ← Complex.exp_add, radicand]
  rw [show (v : ℂ) * I + v * I = 2 * v * I by ring]
  push_cast
  ring

/-- Characteristic equation of the negative continued block at L834. -/
theorem continued_block_det {v k r : ℝ} {ω : ℂ} (a b : ℝ) (z : ℂ)
    (hω : ω ^ 2 = (r : ℂ) ^ 2 + momentum v k ^ 2) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (-blockC ω a b)).det =
      (z + a) ^ 2 - radicand v k r b := by
  rw [← continued_radicand b hω, Matrix.det_fin_two]
  simp [blockC]
  ring_nf
  simp [I_sq]

/-- Both eigenvalues, with the overall minus sign at L834. The frequency
hypothesis has the explicit witness `csqrt ((r : ℂ) ^ 2 + momentum v k ^ 2)`
by `T001_95.csqrt_sq`. This statement also covers a repeated root. -/
theorem continued_block_roots {v k r : ℝ} {ω : ℂ} (a b : ℝ) (z : ℂ)
    (hω : ω ^ 2 = (r : ℂ) ^ 2 + momentum v k ^ 2) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (-blockC ω a b)).det = 0 ↔
      z = -xiC ω a b true ∨ z = -xiC ω a b false := by
  rw [continued_block_det a b z hω, sub_eq_zero,
    ← csqrt_sq (radicand v k r b), sq_eq_sq_iff_eq_or_eq_neg]
  simp only [xiC, continued_radicand b hω, Bool.false_eq_true, ite_true, ite_false]
  rw [or_comm, ← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq]
  rw [show -(a + csqrt (radicand v k r b)) = -csqrt (radicand v k r b) - a by ring,
    show -(a - csqrt (radicand v k r b)) = csqrt (radicand v k r b) - a by ring]

theorem radicand_zero (k r b : ℝ) :
    radicand 0 k r b = ((k ^ 2 - (r ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  simp [radicand]

theorem radicand_pi_div_two (k r b : ℝ) :
    radicand (Real.pi / 2) k r b = -((k ^ 2 + r ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  unfold radicand
  push_cast
  rw [show (2 : ℂ) * (Real.pi / 2) = Real.pi by ring, Complex.exp_pi_mul_I]
  ring

/-- At v = r = 0, k = b = 1 and ω = i, the eigenvalue −a is repeated.
The shifted negative block is nonzero and square-zero, even when a ≠ 0. -/
theorem threshold_example (a : ℝ) :
    let N := -blockC I a 1 + (a : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    I ^ 2 = (0 : ℂ) ^ 2 + momentum 0 1 ^ 2 ∧
    (∀ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (-blockC I a 1)).det =
      (z + a) ^ 2) ∧ N ≠ 0 ∧ N ^ 2 = 0 := by
  intro N
  have hw : I ^ 2 = (0 : ℂ) ^ 2 + momentum 0 1 ^ 2 := by
    simp [momentum, contour_zero, inv_I]
  have hN : N = !![1, -I; -I, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, blockC, I_mul_I]
  refine ⟨hw, ?_, ?_, ?_⟩
  · intro z
    have hω : I ^ 2 = ((0 : ℝ) : ℂ) ^ 2 + momentum 0 1 ^ 2 := by simpa using hw
    rw [continued_block_det a 1 z hω, radicand_zero]
    norm_num
  · rw [hN]
    intro he
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) he
  · rw [hN, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, I_mul_I]

theorem radicand_im (v k r b : ℝ) :
    (radicand v k r b).im = Real.sin (2 * v) * k ^ 2 := by
  unfold radicand
  rw [← Complex.ofReal_pow, show 2 * (v : ℂ) = ((2 * v : ℝ) : ℂ) by push_cast; rfl]
  rw [sub_im, mul_im, ofReal_im, ofReal_im, ofReal_re, Complex.exp_ofReal_mul_I_im]
  ring

theorem radicand_upper {v k : ℝ} (r b : ℝ) (hv : 0 < v) (hv' : v < Real.pi / 2)
    (hk : k ≠ 0) : 0 < (radicand v k r b).im := by
  rw [radicand_im]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (sq_pos_of_ne_zero hk)

/-- Exact collision locus on the source arc. For zero momentum the all-zero
case persists along the whole arc. -/
theorem collision_iff {v : ℝ} (k r b : ℝ) (hv : 0 ≤ v) (hv' : v ≤ Real.pi / 2) :
    radicand v k r b = 0 ↔
      (v = 0 ∧ k ^ 2 = r ^ 2 + b ^ 2) ∨ (k = 0 ∧ r = 0 ∧ b = 0) := by
  by_cases hk : k = 0
  · subst k
    simp [radicand, -Complex.ofReal_pow, -Complex.ofReal_add]
    constructor
    · intro h
      right
      constructor <;> nlinarith [sq_nonneg r, sq_nonneg b]
    · rintro (⟨_, h⟩ | ⟨rfl, rfl⟩)
      · exact h.symm
      · norm_num
  rcases hv.eq_or_lt with h | h
  · subst v
    rw [radicand_zero, ofReal_eq_zero, sub_eq_zero]
    simp [hk]
  rcases hv'.eq_or_lt with h' | h'
  · subst v
    rw [radicand_pi_div_two]
    have hpos : 0 < k ^ 2 + r ^ 2 + b ^ 2 := by
      linarith [sq_pos_of_ne_zero hk, sq_nonneg r, sq_nonneg b]
    simp only [neg_eq_zero, ofReal_eq_zero, hpos.ne', h.ne', hk, false_and, or_false]
  · have him := radicand_upper r b h h' hk
    have hne : radicand v k r b ≠ 0 := by intro he; simp [he] at him
    simp [hne, h.ne', hk]

/-- At each nonzero threshold no holomorphic choice of the square root
exists on a neighborhood in the complex Fourier variable. -/
theorem threshold_branch_point {k r b : ℝ} (hk : k ≠ 0) (h : k ^ 2 = r ^ 2 + b ^ 2) :
    ¬ ∃ f : ℂ → ℂ, DifferentiableAt ℂ f (k : ℂ) ∧
      (fun z => f z ^ 2) =ᶠ[nhds (k : ℂ)] (fun z => z ^ 2 - ((r ^ 2 + b ^ 2 : ℝ) : ℂ)) := by
  rintro ⟨f, hf, he⟩
  have hf0 : f (k : ℂ) = 0 := by
    apply sq_eq_zero_iff.mp
    simpa [← h] using he.eq_of_nhds
  have h₁ := (hf.hasDerivAt.pow 2).congr_of_eventuallyEq he.symm
  have h₂ := ((hasDerivAt_id' (k : ℂ)).pow 2).sub_const ((r ^ 2 + b ^ 2 : ℝ) : ℂ)
  have heq := h₁.unique h₂
  simp [hf0, hk] at heq

theorem csqrt_from_upper {z : ℂ} (h : 0 < z.im) :
    csqrt z = I * csqrt (-z) := by
  refine csqrt_eq_of_sq_eq (by rw [mul_pow, I_sq, csqrt_sq, neg_mul_neg, one_mul]) ?_
  have hneg : (-z).im < 0 := by simpa
  have hn : -z ≠ 0 := by intro he; simp [he] at hneg
  have harg : (-z).arg < 0 := Complex.arg_neg_iff.mpr hneg
  have hsin := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith : (-z).arg / 2 < 0)
    (by linarith [Complex.neg_pi_lt_arg (-z), Real.pi_pos])
  have him : (csqrt (-z)).im < 0 := by
    rw [csqrt, Complex.cpow_def_of_ne_zero hn, Complex.exp_im]
    rw [show (Complex.log (-z) * ((1 : ℂ) / 2)).im = (-z).arg / 2 by simp [Complex.log_im]; ring]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin
  simpa using him

/-- Selection of the root on the upper side. For the principal radicand D,
`i √(-D)` agrees in the open upper half-plane and on the negative real ray. -/
theorem principal_from_upper {z : ℂ} (h : 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)) :
    csqrt z = I * csqrt (-z) := by
  rcases h with h | ⟨hi, hr⟩
  · exact csqrt_from_upper h
  · have hz : z = -(((-z.re : ℝ) : ℂ)) := by apply Complex.ext <;> simp [hi]
    rw [hz, neg_neg, csqrt_ofReal_neg (neg_pos.mpr hr), csqrt_ofReal_nonneg (neg_pos.mpr hr).le]

/-- At v = 0 above threshold, naively evaluating `i √(-D)` on its own cut
instead exchanges the two labels. This concerns labels, not a pole prescription. -/
theorem above_threshold {k r b : ℝ} (h : r ^ 2 + b ^ 2 < k ^ 2) :
    csqrt (radicand 0 k r b) = (Real.sqrt (k ^ 2 - (r ^ 2 + b ^ 2)) : ℂ) ∧
    I * csqrt (-radicand 0 k r b) = -csqrt (radicand 0 k r b) := by
  rw [radicand_zero, csqrt_ofReal_nonneg (sub_pos.mpr h).le, csqrt_ofReal_neg (sub_pos.mpr h),
    ← mul_assoc, I_mul_I, neg_one_mul]
  exact ⟨rfl, rfl⟩

theorem below_threshold {k r b : ℝ} (h : k ^ 2 < r ^ 2 + b ^ 2) :
    csqrt (radicand 0 k r b) = I * (Real.sqrt (r ^ 2 + b ^ 2 - k ^ 2) : ℂ) := by
  rw [radicand_zero, ← neg_sub (r ^ 2 + b ^ 2), ofReal_neg, csqrt_ofReal_neg (sub_pos.mpr h)]

theorem continuous_csqrt_upper : ContinuousOn csqrt {z : ℂ | 0 ≤ z.im} := by
  intro z hz
  change 0 ≤ z.im at hz
  have hc (w : ℂ) (hw : 0 ≤ w.re) : ContinuousAt csqrt w :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl hw) (by norm_num)
  rcases le_or_gt 0 z.re with hr | hr
  · exact (hc z hr).continuousWithinAt
  have hc' : ContinuousAt (fun w : ℂ => I * csqrt (-w)) z :=
    continuousAt_const.mul ((hc (-z) (by simpa using hr.le)).comp continuousAt_id.neg)
  have he (w : ℂ) (hi : 0 ≤ w.im) (h : w.re < 0) : csqrt w = I * csqrt (-w) :=
    principal_from_upper (hi.lt_or_eq.imp_right (fun e => ⟨e.symm, h⟩))
  refine hc'.continuousWithinAt.congr_of_eventuallyEq ?_ (he z hz hr)
  have hlt : ∀ᶠ w : ℂ in nhds z, w.re < 0 :=
    (Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hr))
  filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with w hw hw'
  exact he w hw hw'

/-- The principal label `√D` is continuous along the arc including both
endpoints. For k ≠ 0, D approaches the negative ray at π/2 from above.
For k = 0 it stays fixed. Above threshold, continuity gives the positive
root as the angle tends to zero from above. -/
theorem continuous_principal_arc (k r b : ℝ) :
    ContinuousOn (fun v => csqrt (radicand v k r b)) (Set.Icc 0 (Real.pi / 2)) := by
  have h : Continuous (fun v : ℝ => 2 * (v : ℂ) * I) :=
    (continuous_const.mul Complex.continuous_ofReal).mul continuous_const
  have hc : Continuous (fun v => radicand v k r b) :=
    ((Complex.continuous_exp.comp h).mul continuous_const).sub continuous_const
  refine continuous_csqrt_upper.comp hc.continuousOn ?_
  intro v hv
  change 0 ≤ (radicand v k r b).im
  rw [radicand_im]
  exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [hv.1]) (by linarith [hv.2])) (sq_nonneg _)

end Matrices

section Divergence
open Filter MeasureTheory Asymptotics Bornology
open scoped Topology

/-- Along the positive real axis, a nonzero complex polynomial is asymptotic to its leading monomial. -/
theorem tendsto_eval_div_leading_monomial {P : Polynomial ℂ} (hP : P ≠ 0) :
    Tendsto (fun t : ℝ => P.eval (t : ℂ) / (P.leadingCoeff * (t : ℂ) ^ P.natDegree))
      atTop (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa using (tendsto_abs_atTop_atTop (G := ℝ))
  have he := (Polynomial.isEquivalent_cobounded_leading_monomial (P := P)).comp_tendsto ht
  apply (isEquivalent_iff_tendsto_one _).mp he
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))

/-- A function tending to a finite limit cannot have a derivative uniformly positive on a ray. -/
theorem not_tendsto_of_eventually_deriv_ge_half {G D : ℝ → ℝ} (hD : ∀ t, HasDerivAt G (D t) t)
    (hd : ∀ᶠ t in atTop, 1 / 2 ≤ D t) (L : ℝ) : ¬ Tendsto G atTop (𝓝 L) := by
  intro h
  have hdiff : Tendsto (fun t : ℝ => G (t + 1) - G t) atTop (𝓝 0) := by
    simpa using (h.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub h
  obtain ⟨A, hA⟩ := eventually_atTop.1 hd
  obtain ⟨t, ht, ht'⟩ := ((eventually_ge_atTop A).and
    (hdiff.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hc : Continuous G := continuous_iff_continuousAt.2 fun t => (hD t).continuousAt
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope G D (show t < t + 1 by linarith)
    hc.continuousOn (fun x _ => hD x)
  rw [show t + 1 - t = 1 by ring, div_one] at he
  exact ht'.not_ge (he ▸ hA x (ht.trans hx.1.le))

/-- The compensating exponential has norm at most one throughout the closed left half-plane. -/
theorem norm_gaussian_compensator_le_one {z : ℂ} (hz : z.re ≤ 0) (t : ℝ) :
    ‖Complex.exp (z * (t : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg t)

/-- The extra factor from differentiating the compensator is controlled by one power of
the variable, or by strict exponential decay when the polynomial is constant. -/
theorem eventually_gaussian_compensator_bound {z : ℂ} {n : ℕ} (hz : z.re ≤ 0)
    (hcase : z.re < 0 ∨ 0 < n) :
    ∀ᶠ t : ℝ in atTop, ‖Complex.exp (z * (t : ℂ) ^ 2) * (t : ℂ) / (t : ℂ) ^ n‖ ≤ 1 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1 / -z.re)] with t ht ht'
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
    div_le_iff₀ (pow_pos ht0 _), one_mul]
  rcases hcase with hneg | hn
  · refine le_trans ?_ (one_le_pow₀ ht)
    have hmul := mul_le_mul_of_nonneg_left ((div_le_iff₀ (neg_pos.mpr hneg)).mp ht') ht0.le
    rw [Complex.norm_exp, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [← neg_neg (z.re * t ^ 2), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact le_trans (by nlinarith : t ≤ -(z.re * t ^ 2) + 1) (Real.add_one_le_exp _)
  · exact (mul_le_of_le_one_left ht0.le (norm_gaussian_compensator_le_one hz t)).trans
      (le_self_pow₀ ht hn.ne')

/-- No nonzero polynomial times this Gaussian is Lebesgue integrable on the real line
when the real part of the Gaussian coefficient is nonpositive. -/
theorem not_integrable_polynomial_gaussian {P : Polynomial ℂ} {z : ℂ}
    (hP : P ≠ 0) (hz : z.re ≤ 0) :
    ¬ Integrable (fun t : ℝ => P.eval (t : ℂ) * Complex.exp (-z * (t : ℂ) ^ 2)) := by
  intro hi
  have hc : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have he := (tendsto_eval_div_leading_monomial hP).norm.eventually_const_lt
    (show (1 : ℝ) / 2 < ‖(1 : ℂ)‖ by norm_num)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (he.and (eventually_ge_atTop (1 : ℝ)))
  have hconst : IntegrableOn (fun _ : ℝ => ‖P.leadingCoeff‖ / 2) (Set.Ioi A) := by
    refine hi.norm.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨h, ht1⟩ := hA t ht.le
    have ht0 : 0 < t := zero_lt_one.trans_le ht1
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      lt_div_iff₀ (by positivity)] at h
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul]
    have hn : 1 ≤ ‖Complex.exp (-z * (t : ℂ) ^ 2)‖ := by
      rw [Complex.norm_exp, Real.one_le_exp_iff, ← Complex.ofReal_pow]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      exact mul_nonneg (neg_nonneg.mpr hz) (sq_nonneg t)
    refine le_trans ?_ (le_mul_of_one_le_right (norm_nonneg _) hn)
    refine le_trans ?_ h.le
    linarith [le_mul_of_one_le_right hc.le (one_le_pow₀ (n := P.natDegree) ht1)]
  have hn : ‖P.leadingCoeff‖ / 2 ≠ 0 := by positivity
  simp [integrableOn_const_iff, hn, Real.volume_Ioi] at hconst

/-- Product rule for the rescaled tail of an antiderivative. -/
theorem hasDerivAt_rescaled_gaussian_tail {P : Polynomial ℂ} {z : ℂ} {F : ℝ → ℂ}
    {t : ℝ} (hF : HasDerivAt F (P.eval (t : ℂ) * Complex.exp (-z * (t : ℂ) ^ 2)) t) :
    HasDerivAt (fun x : ℝ => F x * Complex.exp (z * (x : ℂ) ^ 2))
      (P.eval (t : ℂ) + F t * (2 * z) * (Complex.exp (z * (t : ℂ) ^ 2) * (t : ℂ))) t := by
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (z * (x : ℂ) ^ 2))
      (Complex.exp (z * (t : ℂ) ^ 2) * (z * (2 * (t : ℂ)))) t := by
    simpa using (((hasDerivAt_id' t).ofReal_comp.pow 2).const_mul z).cexp
  convert hF.fun_mul hd using 1
  rw [neg_mul, mul_assoc (P.eval _), ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]
  ring

/-- A complex-valued function with derivative asymptotic to a positive power or the
constant one along the real axis cannot tend to zero. -/
theorem not_tendsto_zero_of_deriv_div_pow {G D : ℝ → ℂ} {n : ℕ}
    (hD : ∀ t, HasDerivAt G (D t) t)
    (hd : Tendsto (fun t : ℝ => D t / (t : ℂ) ^ n) atTop (𝓝 1)) :
    ¬ Tendsto G atTop (𝓝 0) := by
  intro hG
  have hre : ∀ t, HasDerivAt (fun x => (G x).re) (D t).re t :=
    fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hD t)
  refine not_tendsto_of_eventually_deriv_ge_half hre ?_ _
    (Complex.continuous_re.continuousAt.tendsto.comp hG)
  have he := (Complex.continuous_re.continuousAt.tendsto.comp hd).eventually_const_lt
    (show (1 : ℝ) / 2 < (1 : ℂ).re by norm_num)
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  change 1 / 2 < (D t / (t : ℂ) ^ n).re at ht
  rw [← Complex.ofReal_pow, Complex.div_ofReal_re, lt_div_iff₀ (pow_pos ht0 _)] at ht
  exact (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ ht1)).trans ht.le

/-- On the closed left half-plane, the one-sided improper integral diverges for
nonconstant polynomials. On the open left half-plane it also diverges for
nonzero constants. -/
theorem not_tendsto_polynomial_gaussian {P : Polynomial ℂ} {z : ℂ}
    (hP : P ≠ 0) (hz : z.re ≤ 0) (hcase : z.re < 0 ∨ 0 < P.natDegree) (L : ℂ) :
    ¬ Tendsto (fun R : ℝ =>
      ∫ t in (0 : ℝ)..R, P.eval (t : ℂ) * Complex.exp (-z * (t : ℂ) ^ 2)) atTop (𝓝 L) := by
  intro h
  let f := fun t : ℝ => P.eval (t : ℂ) * Complex.exp (-z * (t : ℂ) ^ 2)
  let F := fun R : ℝ => (∫ t in (0 : ℝ)..R, f t) - L
  have hf : Continuous f := by unfold f; fun_prop
  have hF : ∀ t, HasDerivAt F (f t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).sub_const L
  have hF0 : Tendsto F atTop (𝓝 0) := by simpa [F, f] using h.sub_const L
  let E := fun t : ℝ => Complex.exp (z * (t : ℂ) ^ 2)
  let G := fun t : ℝ => F t * E t / P.leadingCoeff
  let D := fun t : ℝ =>
    (P.eval (t : ℂ) + F t * (2 * z) * (E t * (t : ℂ))) / P.leadingCoeff
  have hG : ∀ t, HasDerivAt G (D t) t := fun t =>
    (hasDerivAt_rescaled_gaussian_tail (P := P) (z := z) (hF t)).div_const _
  have hG0 : Tendsto G atTop (𝓝 0) := by
    have hFE : Tendsto (fun t => F t * E t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (show Tendsto (fun t => ‖F t‖) atTop (𝓝 0) by
        simpa using hF0.norm)
      exact Eventually.of_forall fun t => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_gaussian_compensator_le_one hz t)
    simpa [G] using hFE.div_const P.leadingCoeff
  refine not_tendsto_zero_of_deriv_div_pow (n := P.natDegree) hG ?_ hG0
  have herr : Tendsto (fun t : ℝ =>
      (F t * (2 * z) / P.leadingCoeff) * (E t * (t : ℂ) / (t : ℂ) ^ P.natDegree))
      atTop (𝓝 0) := by
    have hr := ((hF0.mul_const (2 * z)).div_const P.leadingCoeff).norm
    simp only [zero_mul, zero_div, norm_zero] at hr
    refine squeeze_zero_norm' ?_ hr
    filter_upwards [eventually_gaussian_compensator_bound hz hcase] with t ht
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ht
  have hsum := (tendsto_eval_div_leading_monomial hP).add herr
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun t => ?_)
  dsimp only [D]
  ring

end Divergence

section Fresnel
open Filter MeasureTheory Set
open scoped Topology

def fresnelKernel (z : ℂ) (t : ℝ) : ℂ := Complex.exp (-z * (t : ℂ) ^ 2)

def fresnelRemainder (z : ℂ) (t : ℝ) : ℂ := fresnelKernel z t / (t : ℂ) ^ 2

lemma fresnelKernel_bound {z : ℂ} (hre : 0 ≤ z.re) (t : ℝ) :
    ‖fresnelKernel z t‖ ≤ 1 := by
  rw [fresnelKernel, norm_cexp_neg_mul_sq, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hre) (sq_nonneg _)

lemma fresnelRemainder_bound {z : ℂ} (hre : 0 ≤ z.re) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), ‖fresnelRemainder z t‖ ≤ t ^ (-2 : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_trans zero_le_one (le_of_lt ht)
  rw [fresnelRemainder, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht0, Real.rpow_neg ht0, Real.rpow_two, ← one_div]
  exact div_le_div_of_nonneg_right (fresnelKernel_bound hre t) (sq_nonneg _)

lemma fresnelRemainder_integrable {z : ℂ} (hre : 0 ≤ z.re) :
    IntegrableOn (fresnelRemainder z) (Ioi 1) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    zero_lt_one) ?_ (fresnelRemainder_bound hre)
  apply Measurable.aestronglyMeasurable
  unfold fresnelRemainder fresnelKernel
  fun_prop

lemma fresnel_derivative (z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => fresnelKernel z x / (x : ℂ))
      (-2 * z * fresnelKernel z t - fresnelRemainder z t) t := by
  have h : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ((((h.fun_pow 2).const_mul (-z)).cexp).fun_div h ht').congr_deriv ?_
  unfold fresnelRemainder fresnelKernel
  norm_num
  field_simp

lemma fresnel_boundary_zero {z : ℂ} (hre : 0 ≤ z.re) :
    Tendsto (fun R : ℝ => fresnelKernel z R / (R : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ tendsto_inv_atTop_zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, ← one_div]
  exact div_le_div_of_nonneg_right (fresnelKernel_bound hre R) hR.le

def fresnelValue (z : ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..1, fresnelKernel z t) +
    (fresnelKernel z 1 - ∫ t : ℝ in Ioi 1, fresnelRemainder z t) / (2 * z)

/-- For Re z ≥ 0 and z ≠ 0, integration by parts on the tail reduces convergence
to an integrable remainder. -/
lemma tendsto_fresnelValue {z : ℂ} (hre : 0 ≤ z.re) (hz : z ≠ 0) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, fresnelKernel z t) atTop (𝓝 (fresnelValue z)) := by
  have hi := fresnelRemainder_integrable hre
  have ht := intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id
  have h := ((((fresnel_boundary_zero hre).const_sub (fresnelKernel z 1)).sub ht).div_const
    (2 * z)).const_add (∫ t in (0 : ℝ)..1, fresnelKernel z t)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  have hc : Continuous (fresnelKernel z) := by unfold fresnelKernel; fun_prop
  have hg := hc.intervalIntegrable (μ := volume) 1 R
  have hr := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => fresnelKernel z t / (t : ℂ))
    (fun t ht => fresnel_derivative z (zero_lt_one.trans_le ((uIcc_of_le hR ▸ ht).1)))
    ((hg.const_mul (-2 * z)).sub hr)
  rw [intervalIntegral.integral_sub (hg.const_mul _) hr, intervalIntegral.integral_const_mul,
    Complex.ofReal_one, div_one] at he
  dsimp only [id]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1) hg]
  congr 1
  apply (div_eq_iff (mul_ne_zero two_ne_zero hz)).mpr
  linear_combination he

/-- The absolutely convergent representation is continuous up to the imaginary axis
away from the origin. -/
lemma fresnelValue_continuousWithinAt {z : ℂ} (hz : z ≠ 0) :
    ContinuousWithinAt fresnelValue {w : ℂ | 0 < w.re} z := by
  have hre : ∀ᶠ w in 𝓝[{w : ℂ | 0 < w.re}] z, 0 ≤ w.re :=
    eventually_mem_nhdsWithin.mono fun _ hw => le_of_lt hw
  have hfirst : ContinuousWithinAt (fun w => ∫ t in (0 : ℝ)..1, fresnelKernel w t)
      {w : ℂ | 0 < w.re} z := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fresnelKernel) (bound := fun _ => 1) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun _ => by unfold fresnelKernel; fun_prop
    · exact hre.mono fun _ hw => ae_of_all _ fun t _ => fresnelKernel_bound hw t
    · exact ae_of_all _ fun t _ => by unfold fresnelKernel; fun_prop
  have htail : ContinuousWithinAt (fun w => ∫ t : ℝ in Ioi 1, fresnelRemainder w t)
      {w : ℂ | 0 < w.re} z := by
    refine continuousWithinAt_of_dominated (F := fresnelRemainder)
      (hre.mono fun _ hw => (fresnelRemainder_integrable hw).aestronglyMeasurable)
      (hre.mono fun _ hw => fresnelRemainder_bound hw)
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one) ?_
    exact ae_of_all _ fun t => by unfold fresnelRemainder fresnelKernel; fun_prop
  have hmid : ContinuousWithinAt (fun w => fresnelKernel w 1) {w : ℂ | 0 < w.re} z := by
    unfold fresnelKernel
    fun_prop
  exact hfirst.add ((hmid.sub htail).div
    (continuousWithinAt_const.mul continuousWithinAt_id) (mul_ne_zero two_ne_zero hz))

lemma fresnelValue_damped {z : ℂ} (hre : 0 < z.re) :
    fresnelValue z = (Real.pi / z : ℂ) ^ (1 / 2 : ℂ) / 2 := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at hre
  rw [← integral_gaussian_complex_Ioi hre]
  exact tendsto_nhds_unique (tendsto_fresnelValue hre.le hz)
    (intervalIntegral_tendsto_integral_Ioi 0
      (integrable_cexp_neg_mul_sq hre).integrableOn tendsto_id)

/-- The improper half-line Gaussian integral on the punctured imaginary axis,
with the principal complex square root. -/
theorem tendsto_fresnel_Ioi {z : ℂ} (hre : z.re = 0) (hz : z ≠ 0) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.exp (-z * (t : ℂ) ^ 2)) atTop
      (𝓝 ((Real.pi / z : ℂ) ^ (1 / 2 : ℂ) / 2)) := by
  have hslit : (Real.pi / z : ℂ) ∈ Complex.slitPlane := by
    have him : z.im ≠ 0 := fun h => hz (Complex.ext hre h)
    right
    rw [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, zero_div, zero_sub]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero him)
      (Complex.normSq_pos.mpr hz).ne')
  have hd : Tendsto (fun ε : ℝ => z + (ε : ℂ)) (𝓝[>] 0) (𝓝[{w : ℂ | 0 < w.re}] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto.const_add z
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa [hre] using hε
  have h := (fresnelValue_continuousWithinAt hz).tendsto.comp hd
  have hformula : ContinuousAt (fun w : ℂ => (Real.pi / w : ℂ) ^ (1 / 2 : ℂ) / 2) z :=
    ((continuousAt_cpow_const hslit).comp (continuousAt_const.div continuousAt_id hz)).div_const _
  have heq : fresnelValue z = (Real.pi / z : ℂ) ^ (1 / 2 : ℂ) / 2 := by
    refine tendsto_nhds_unique h
      ((hformula.tendsto.comp (tendsto_nhdsWithin_iff.mp hd).1).congr' ?_)
    filter_upwards [(tendsto_nhdsWithin_iff.mp hd).2] with ε hε
    exact (fresnelValue_damped hε).symm
  rw [← heq]
  exact tendsto_fresnelValue (le_of_eq hre.symm) hz

end Fresnel

section Gaussian
open MeasureTheory Filter
open scoped Topology ComplexConjugate

def gaussTerm (z : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^n * Complex.exp (-z * (t : ℂ)^2)

lemma term_integrable {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Integrable (gaussTerm z n) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq hz
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (-1:ℝ) < (n : ℝ))
  simp only [Real.rpow_natCast] at hi
  refine ⟨by unfold gaussTerm; fun_prop, ?_⟩
  have hh := hi.hasFiniteIntegral
  rw [← hasFiniteIntegral_norm_iff] at hh ⊢
  simpa only [gaussTerm, norm_mul, norm_pow, Complex.norm_real, norm_cexp_neg_mul_sq,
    Real.norm_of_nonneg (Real.exp_pos _).le] using hh

def moment (z : ℂ) (n : ℕ) := ∫ t : ℝ, gaussTerm z n t

lemma term_deriv (z : ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (gaussTerm z n)
      ((n : ℂ) * gaussTerm z (n-1) t - (2*z) * gaussTerm z (n+1) t) t := by
  have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  refine ((ht.pow n).fun_mul (((ht.pow 2).const_mul (-z)).cexp)).congr_deriv ?_
  simp only [Pi.pow_apply, gaussTerm, Nat.cast_ofNat, Nat.reduceSub]
  ring

lemma moment_step {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    (2*z) * moment z (n+1) = (n : ℂ) * moment z (n-1) := by
  have h₁ := (term_integrable hz (n-1)).const_mul (n : ℂ)
  have h₂ := (term_integrable hz (n+1)).const_mul (2*z)
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (term_deriv z n)
    (h₁.sub h₂) (term_integrable hz n)
  rw [integral_sub h₁ h₂, integral_const_mul, integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

lemma root_orientation {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : 0 < c.re) :
    c * ((Real.pi : ℂ) / (a * c^2)) ^ (1/2 : ℂ) = ↑(Real.sqrt (Real.pi / a)) := by
  have hc' : c ≠ 0 := by intro h; simp [h] at hc
  have hr : 0 < ((Real.sqrt (Real.pi / a) : ℂ) / c).re := by
    rw [Complex.div_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    have := Complex.normSq_pos.mpr hc'
    positivity
  have he : (Real.pi : ℂ) / (a*c^2) = ((Real.sqrt (Real.pi / a) : ℂ) / c)^2 := by
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_div]
    ring
  rw [he, one_div, Complex.sq_cpow_two_inv hr, mul_div_cancel₀ _ hc']

lemma decay_re {a : ℝ} (ha : 0 < a) {c : ℂ} (hd : 0 < (c^2).re) :
    0 < ((a : ℂ) * c^2).re := by
  simpa [Complex.mul_re] using mul_pos ha hd

lemma moment_rotate {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : 0 < c.re)
    (hd : 0 < (c^2).re) (n : ℕ) :
    c^(n+1) * moment (a * c^2) n = moment a n := by
  have h := decay_re ha hd
  have h' : 0 < (a : ℂ).re := ha
  have hne : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [moment, gaussTerm, pow_zero, one_mul, integral_gaussian_complex h,
      integral_gaussian_complex h', zero_add, pow_one]
    rw [root_orientation ha hc]
    simpa using (root_orientation ha (c := 1) (by simp)).symm
  | one =>
    have hz (z : ℂ) (hp : 0 < z.re) : moment z 1 = 0 := by
      have hn : z ≠ 0 := by intro he; simp [he] at hp
      simpa [hn] using moment_step hp 0
    rw [hz _ h, hz _ h', mul_zero]
  | more n ih _ =>
    apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) hne)
    have hw := moment_step h (n+1)
    have hw' := moment_step h' (n+1)
    simp only [Nat.add_sub_cancel] at hw hw'
    calc
      _ = c^(n+1) * (2 * ((a : ℂ) * c^2) * moment (a*c^2) (n+1+1)) := by ring
      _ = _ := by rw [hw, hw', mul_left_comm, ih]

/-- The oriented integrand includes the Jacobian. The polynomial will be
the product of the continued adjoint polynomial and the second mode. -/
def ray (a : ℝ) (P : Polynomial ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  c * P.eval (c * t) * Complex.exp (-(a : ℂ) * (c * t)^2)

lemma ray_add (a : ℝ) (P Q : Polynomial ℂ) (c : ℂ) :
    ray a (P + Q) c = fun t => ray a P c t + ray a Q c t := by
  ext t
  simp [ray, mul_add, add_mul]

lemma ray_monomial (a : ℝ) (n : ℕ) (b c : ℂ) :
    ray a (Polynomial.monomial n b) c =
      fun t => b * c^(n+1) * gaussTerm (a*c^2) n t := by
  funext t
  simp only [ray, Polynomial.eval_monomial, gaussTerm, mul_pow]
  ring_nf

theorem ray_integrable {a : ℝ} (ha : 0 < a) {c : ℂ} (hd : 0 < (c^2).re)
    (P : Polynomial ℂ) : Integrable (ray a P c) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [ray_add]; exact hp.add hq
  | monomial n b =>
    rw [ray_monomial]
    exact (term_integrable (decay_re ha hd) n).const_mul _

theorem ray_rotate {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : 0 < c.re)
    (hd : 0 < (c^2).re) (P : Polynomial ℂ) :
    (∫ t, ray a P c t) = ∫ t, ray a P 1 t := by
  have hd' : 0 < ((1:ℂ)^2).re := by simp
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [ray_add, ray_add, integral_add (ray_integrable ha hd P) (ray_integrable ha hd Q),
      integral_add (ray_integrable ha hd' P) (ray_integrable ha hd' Q), hp, hq]
  | monomial n b =>
    rw [ray_monomial, ray_monomial, integral_const_mul, integral_const_mul,
        mul_assoc, show (∫ t, gaussTerm (a*c^2) n t) = moment (a*c^2) n from rfl,
        moment_rotate ha hc hd, one_pow, mul_one, one_pow, mul_one]
    rfl

/-- Reversing the orientation changes the sign, even in a decay sector. -/
theorem ray_reverse (a : ℝ) (P : Polynomial ℂ) (c : ℂ) :
    (∫ t, ray a P (-c) t) = -(∫ t, ray a P c t) := by
  rw [← integral_neg_eq_self (ray a P c) volume, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [ray, Complex.ofReal_neg, mul_neg, neg_mul]

/-- Reflection agrees with ordinary conjugation on real arguments.
`packet_entire` proves holomorphy for scalar polynomial Gaussian packets
and their reflections. -/
def reflectMode (f : ℂ → ℂ) (z : ℂ) : ℂ := conj (f (conj z))

def packet (a : ℝ) (P : Polynomial ℂ) (z : ℂ) :=
  P.eval z * Complex.exp (-(a : ℂ) * z^2 / 2)

lemma reflect_packet (a : ℝ) (P : Polynomial ℂ) :
    reflectMode (packet a P) = packet a (P.map (starRingEnd ℂ)) := by
  funext z
  have hinv (w : ℂ) : conj (conj w) = w := star_star w
  have he := Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (conj z)
  rw [hinv] at he
  unfold reflectMode packet
  rw [he, map_mul, ← Complex.exp_conj, map_div₀, map_mul, map_neg, map_pow,
    Complex.conj_ofReal, map_ofNat, hinv]

theorem packet_entire (a : ℝ) (P : Polynomial ℂ) :
    Differentiable ℂ (packet a P) ∧ Differentiable ℂ (reflectMode (packet a P)) := by
  rw [reflect_packet]
  unfold packet
  constructor <;> fun_prop

/-- Use the principal power at both insertions of a discrete mode. -/
def root (c : ℂ) : ℂ := c ^ (1 / 2 : ℂ)

theorem root_sq (c : ℂ) : root c ^ 2 = c := by
  rw [root, ← Complex.cpow_mul_nat]
  norm_num

lemma unit_mul_conj {c : ℂ} (h : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

lemma root_unit {c : ℂ} (h : ‖c‖ = 1) : ‖root c‖ = 1 := by
  have he := congrArg norm (root_sq c)
  rw [norm_pow, h] at he
  nlinarith [norm_nonneg (root c)]

def transport (c : ℂ) (f : ℂ → ℂ) (t : ℂ) := root c * f (c*t)

/-- L844 (eq:modes). For |c| = 1, reflect before substituting the complex
argument. This identity holds for any function. The differentiability
hypotheses for analytic transport are separate. -/
theorem adjoint_discrete {c : ℂ} (h : ‖c‖ = 1) (f : ℂ → ℂ) (t : ℂ) :
    transport c (reflectMode f) t = c * reflectMode (transport c f) (c^2*t) := by
  have he : c * conj (root c) = root c := by
    calc
      _ = root c * (root c * conj (root c)) := by rw [← mul_assoc, ← sq, root_sq]
      _ = _ := by rw [unit_mul_conj (root_unit h), mul_one]
  have hc : c * conj (c ^ 2 * t) = conj (c * t) := by
    rw [map_mul, map_pow, map_mul, sq, ← mul_assoc, ← mul_assoc, unit_mul_conj h, one_mul]
  unfold reflectMode transport
  rw [hc, map_mul _ (root c), ← mul_assoc, he]

/-- The holomorphy input of L856 in one variable. This transports
differentiability and makes no assertion about decay at infinity. -/
theorem analytic_transport (c : ℂ) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hr : Differentiable ℂ (reflectMode f)) :
    Differentiable ℂ (transport c f) ∧ Differentiable ℂ (transport c (reflectMode f)) := by
  unfold transport
  constructor
  · exact (hf.comp (differentiable_const _ |>.mul differentiable_id)).const_mul _
  · exact (hr.comp (differentiable_const _ |>.mul differentiable_id)).const_mul _

def reflectTwo (F : ℂ → ℂ → ℂ) (k t : ℂ) := conj (F (conj k) (conj t))

def continuum (c : ℂ) (F : ℂ → ℂ → ℂ) (k t : ℂ) := F (c⁻¹*k) (c*t)

/-- L846–853. For |c| = 1 both arguments change and the continuum normalization has
no discrete square root. This is a substitution identity on functions. -/
theorem adjoint_continuum {c : ℂ} (h : ‖c‖ = 1) (F : ℂ → ℂ → ℂ) (k t : ℂ) :
    continuum c (reflectTwo F) k t =
      reflectTwo (continuum c F) ((c⁻¹)^2*k) (c^2*t) := by
  have aux {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) : w * conj (w^2*z) = conj (w*z) := by
    rw [map_mul, map_pow, map_mul, sq, ← mul_assoc, ← mul_assoc, unit_mul_conj hw, one_mul]
  unfold reflectTwo continuum
  rw [aux h, aux (show ‖c⁻¹‖ = 1 by simp [h])]

theorem pair_formula (a b : ℝ) (P Q : Polynomial ℂ) (c : ℂ) (t : ℝ) :
    transport c (reflectMode (packet a P)) t * transport c (packet b Q) t =
      ray ((a+b)/2) (P.map (starRingEnd ℂ) * Q) c t := by
  rw [reflect_packet]
  simp only [transport, packet, ray, Polynomial.eval_mul]
  push_cast
  rw [show ∀ x y u v : ℂ, root c * (x * u) * (root c * (y * v)) =
    c * (x * y) * (u * v) from fun x y u v => by
      conv_rhs => lhs; lhs; rw [← root_sq c]
      ring, ← Complex.exp_add]
  congr 2
  ring

/-- Multiplication and substitution preserve the degree for a nonzero contour. -/
def pulled (c : ℂ) (P : Polynomial ℂ) :=
  Polynomial.C c * P.comp (Polynomial.C c * Polynomial.X)

lemma pulled_degree {c : ℂ} (hc : c ≠ 0) (P : Polynomial ℂ) :
    (pulled c P).natDegree = P.natDegree := by
  rw [pulled, Polynomial.natDegree_C_mul hc, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul_X c hc, mul_one]

lemma pulled_ne {c : ℂ} (hc : c ≠ 0) {P : Polynomial ℂ} (hp : P ≠ 0) :
    pulled c P ≠ 0 := by
  refine mul_ne_zero (Polynomial.C_ne_zero.mpr hc) ?_
  rw [Ne, Polynomial.comp_eq_zero_iff]
  rintro (h | ⟨_, h⟩)
  · exact hp h
  · have := congrArg Polynomial.natDegree h
    simp [Polynomial.natDegree_C_mul_X c hc] at this

lemma ray_pulled (a : ℝ) (P : Polynomial ℂ) (c : ℂ) :
    ray a P c = fun t : ℝ => (pulled c P).eval (t : ℂ) *
      Complex.exp (-((a : ℂ) * c^2) * (t : ℂ)^2) := by
  funext t
  simp [ray, pulled, Polynomial.eval_comp, mul_pow, mul_assoc]

/-- Require integrability on compact intervals as well as a separate limit
at each end. This excludes spurious zero values of totalized integrals. -/
def Ordinary (f : ℝ → ℂ) (I : ℂ) : Prop :=
  LocallyIntegrable f volume ∧
  ∃ l r : ℂ, Tendsto (fun R : ℝ => ∫ t in -R..(0:ℝ), f t) atTop (𝓝 l) ∧
    Tendsto (fun R : ℝ => ∫ t in (0:ℝ)..R, f t) atTop (𝓝 r) ∧ l+r = I

theorem ordinary_of_integrable {f : ℝ → ℂ} (h : Integrable f) :
    Ordinary f (∫ t, f t) := by
  refine ⟨h.locallyIntegrable, _, _,
    intervalIntegral_tendsto_integral_Iic 0 h.integrableOn tendsto_neg_atTop_atBot,
    intervalIntegral_tendsto_integral_Ioi 0 h.integrableOn tendsto_id, ?_⟩
  simpa only [Set.compl_Iic] using integral_add_compl (s := Set.Iic 0) measurableSet_Iic h

/-- For a > 0 and c ≠ 0 on the boundary, a nonzero constant gives a conditional
integral. Zero is included trivially. Apply the Jacobian after the principal power. -/
theorem ray_boundary {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : c ≠ 0) (hd : (c^2).re = 0)
    (b : ℂ) : Ordinary (ray a (Polynomial.C b) c)
      (c * b * ((Real.pi : ℂ) / (a * c^2)) ^ (1/2 : ℂ)) := by
  let z := (a : ℂ) * c^2
  have hre : z.re = 0 := by simp [z, Complex.mul_re, hd]
  have hn : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne') (pow_ne_zero _ hc)
  let f := ray a (Polynomial.C b) c
  have h : Tendsto (fun R : ℝ => ∫ t in (0:ℝ)..R, f t) atTop
      (𝓝 (c * b * (((Real.pi : ℂ) / z) ^ (1/2 : ℂ) / 2))) := by
    refine ((tendsto_fresnel_Ioi hre hn).const_mul (c*b)).congr' ?_
    filter_upwards with R
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp [f, z, ray, mul_pow, mul_assoc]
  have hev (R : ℝ) : (∫ t in -R..(0:ℝ), f t) = ∫ t in (0:ℝ)..R, f t := by
    have hh := intervalIntegral.integral_comp_neg (a := 0) (b := R) f
    rw [neg_zero] at hh
    rw [← hh]
    apply intervalIntegral.integral_congr
    intro t _
    simp [f, ray]
  have hf : Continuous f := by unfold f ray; fun_prop
  exact ⟨hf.locallyIntegrable, _, _, h.congr' (Eventually.of_forall fun R => (hev R).symm),
    h, by unfold z; ring⟩

theorem absolute_iff {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : c ≠ 0) (P : Polynomial ℂ) :
    Integrable (ray a P c) ↔ P = 0 ∨ 0 < (c^2).re := by
  constructor
  · intro hi
    by_contra! h
    rw [ray_pulled] at hi
    apply not_integrable_polynomial_gaussian (pulled_ne hc h.1) _ hi
    simpa [Complex.mul_re] using mul_nonpos_of_nonneg_of_nonpos ha.le h.2
  · rintro (rfl | hd)
    · have he : ray a 0 c = fun _ => 0 := by funext t; simp [ray]
      rw [he]
      exact integrable_zero _ _ _
    · exact ray_integrable ha hd P

/-- Separate half-line limits exclude cancellations in a symmetric principal value. -/
theorem ordinary_iff {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : c ≠ 0) (P : Polynomial ℂ) :
    (∃ I, Ordinary (ray a P c) I) ↔ P = 0 ∨ 0 < (c^2).re ∨
      (c^2).re = 0 ∧ P.natDegree = 0 := by
  constructor
  · rintro ⟨_, _, _, R, _, hR, _⟩
    by_contra! h
    obtain ⟨hp, hd, hn⟩ := h
    rw [ray_pulled] at hR
    have hz : ((a : ℂ)*c^2).re = a * (c^2).re := by simp [Complex.mul_re]
    apply not_tendsto_polynomial_gaussian (pulled_ne hc hp)
      (hz.le.trans (mul_nonpos_of_nonneg_of_nonpos ha.le hd)) _ R hR
    rcases hd.eq_or_lt with he | hl
    · exact Or.inr (by rw [pulled_degree hc]; exact Nat.pos_of_ne_zero (hn he))
    · exact Or.inl (hz.trans_lt (mul_neg_of_pos_of_neg ha hl))
  · rintro (hp | hd | ⟨hd,hp⟩)
    · exact ⟨_, ordinary_of_integrable ((absolute_iff ha hc P).mpr (.inl hp))⟩
    · exact ⟨_, ordinary_of_integrable (ray_integrable ha hd P)⟩
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
      exact ⟨_, ray_boundary ha hc hd _⟩

theorem contour_coordinates (v : ℝ) :
    (contour v).re = Real.sin v ∧ (contour v ^ 2).re = -Real.cos (2*v) := by
  rw [contour_sq, contour]
  simp [Complex.mul_re, Complex.exp_re, Complex.exp_im, Complex.mul_im]

theorem angle_decay {v : ℝ} (hv : 0 ≤ v) (hw : v ≤ Real.pi / 2) :
    (0 < (contour v ^ 2).re ↔ Real.pi / 4 < v) ∧
    ((contour v ^ 2).re = 0 ↔ v = Real.pi / 4) := by
  rw [(contour_coordinates v).2]
  rcases lt_trichotomy v (Real.pi / 4) with h | h | h
  · have hc := Real.cos_pos_of_mem_Ioo (x := 2*v) ⟨by linarith [Real.pi_pos], by linarith⟩
    exact ⟨iff_of_false (by linarith) (by linarith), iff_of_false (by linarith) h.ne⟩
  · subst v
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    simp
  · have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ Real.pi / 2)
      (by linarith : 2 * v ≤ Real.pi) (by linarith)
    rw [Real.cos_pi_div_two] at hc
    exact ⟨iff_of_true (by linarith) h, iff_of_false (by linarith) h.ne'⟩

/-- For positive width and 0 ≤ v ≤ π/2, a nonzero product polynomial gives
an absolutely convergent discrete pairing precisely above π/4.
At π/4 only the constant case survives as an ordinary improper integral. -/
theorem arc_classification {a v : ℝ} (ha : 0 < a) {P : Polynomial ℂ} (hp : P ≠ 0)
    (hv : 0 ≤ v) (hw : v ≤ Real.pi / 2) :
    (Integrable (ray a P (contour v)) ↔ Real.pi / 4 < v) ∧
    ((∃ I, Ordinary (ray a P (contour v)) I) ↔
      Real.pi / 4 < v ∨ v = Real.pi / 4 ∧ P.natDegree = 0) := by
  rw [absolute_iff ha (contour_ne_zero v), ordinary_iff ha (contour_ne_zero v),
    (angle_decay hv hw).1, (angle_decay hv hw).2]
  simp [hp]

/-- For a > 0 every decaying direction has nonzero real part. The sector
with reversed orientation gives the negative of the real-axis pairing. -/
theorem oriented_integral {a : ℝ} (ha : 0 < a) {c : ℂ} (hd : 0 < (c^2).re)
    (P : Polynomial ℂ) :
    (∫ t, ray a P c t) =
      if 0 < c.re then (∫ t, ray a P 1 t) else -(∫ t, ray a P 1 t) := by
  split_ifs with hc
  · exact ray_rotate ha hc hd P
  · have hn : 0 < (-c).re := by
      simp only [sq, Complex.mul_re] at hd
      rw [Complex.neg_re]
      rcases (not_lt.mp hc).eq_or_lt with he | hl
      · rw [he] at hd
        nlinarith
      · exact neg_pos.mpr hl
    have hr := ray_rotate ha hn (by rwa [neg_sq]) P
    rw [ray_reverse] at hr
    exact neg_eq_iff_eq_neg.mp hr

lemma real_axis_constant {a : ℝ} (ha : 0 < a) (b : ℂ) :
    (∫ t, ray a (Polynomial.C b) 1 t) = b * ↑(Real.sqrt (Real.pi / a)) := by
  have hp : 0 < (a : ℂ).re := ha
  have hs := root_orientation ha (c := 1) (by simp)
  simp only [one_pow, mul_one, one_mul] at hs
  simp only [ray, one_mul, Polynomial.eval_C, integral_const_mul, integral_gaussian_complex hp, hs]

/-- For a > 0, Re c > 0 and Re(c²) = 0 the constant moment keeps its
Euclidean value in the ordinary two-ended sense. -/
theorem boundary_pos {a : ℝ} (ha : 0 < a) {c : ℂ} (hc : 0 < c.re)
    (hd : (c^2).re = 0) (b : ℂ) :
    Ordinary (ray a (Polynomial.C b) c) (∫ t, ray a (Polynomial.C b) 1 t) := by
  have hn : c ≠ 0 := by intro h; simp [h] at hc
  have h := ray_boundary ha hn hd b
  rw [mul_comm c b, mul_assoc, root_orientation ha hc] at h
  rwa [real_axis_constant ha b]

/-- For a > 0 the constant entire function of the contour parameter agrees with
the integral on the Euclidean decay sector. At c=i the nonzero polynomial
has no ordinary integral, even though its continuation is finite. -/
theorem continued_pairing {a : ℝ} (ha : 0 < a) {P : Polynomial ℂ} (hp : P ≠ 0) :
    (∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ c : ℂ, 0 < c.re → 0 < (c^2).re → F c = ∫ t, ray a P c t) ∧
      F Complex.I = ∫ t, ray a P 1 t) ∧
    ¬ ∃ I, Ordinary (ray a P Complex.I) I := by
  refine ⟨⟨fun _ => ∫ t, ray a P 1 t, differentiable_const _,
    fun _ hc hd => (ray_rotate ha hc hd P).symm, rfl⟩, ?_⟩
  rw [ordinary_iff ha Complex.I_ne_zero]
  norm_num [Complex.I_sq, hp]

/-- The nonzero polynomial product is constant exactly when both factors
are constant. Reflection conjugates coefficients without changing the degree. -/
theorem product_degree {P Q : Polynomial ℂ} (hp : P ≠ 0) (hq : Q ≠ 0) :
    P.map (starRingEnd ℂ) * Q ≠ 0 ∧
    (P.map (starRingEnd ℂ) * Q).natDegree = P.natDegree + Q.natDegree := by
  have hi : Function.Injective (starRingEnd ℂ) := (starRingEnd ℂ).injective
  have hn : P.map (starRingEnd ℂ) ≠ 0 := by
    intro h
    apply hp
    exact (Polynomial.map_eq_zero_iff hi).mp h
  exact ⟨mul_ne_zero hn hq, by
    rw [Polynomial.natDegree_mul hn hq, Polynomial.natDegree_map_eq_of_injective hi]⟩

def pairingIntegrand (c : ℂ) (a b : ℝ) (P Q : Polynomial ℂ) (t : ℝ) :=
  transport c (reflectMode (packet a P)) t * transport c (packet b Q) t

/-- The exact domain of the ordinary and Lebesgue pairings of two nonzero
packets on 0 ≤ v ≤ π/2. Their positive widths need not coincide. -/
theorem packet_domain {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    {P Q : Polynomial ℂ} (hp : P ≠ 0) (hq : Q ≠ 0)
    (hv : 0 ≤ v) (hw : v ≤ Real.pi / 2) :
    (Integrable (pairingIntegrand (contour v) a b P Q) ↔ Real.pi / 4 < v) ∧
    ((∃ I, Ordinary (pairingIntegrand (contour v) a b P Q) I) ↔
      Real.pi / 4 < v ∨ v = Real.pi / 4 ∧ P.natDegree = 0 ∧ Q.natDegree = 0) := by
  obtain ⟨hn, he⟩ := product_degree hp hq
  have h := arc_classification (by positivity : 0 < (a+b)/2) hn hv hw
  rw [he, Nat.add_eq_zero_iff] at h
  unfold pairingIntegrand
  simp_rw [pair_formula]
  exact h

theorem packet_preserved {a b v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (P Q : Polynomial ℂ) (hv : Real.pi / 4 < v) (hw : v ≤ Real.pi / 2) :
    (∫ t, pairingIntegrand (contour v) a b P Q t) =
      ∫ t, pairingIntegrand 1 a b P Q t := by
  have h0 : 0 < v := by linarith [Real.pi_pos]
  have hr : 0 < (contour v).re := by
    rw [(contour_coordinates v).1]
    exact Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  unfold pairingIntegrand
  simp_rw [pair_formula]
  exact ray_rotate (by positivity) hr ((angle_decay h0.le hw).1.mpr hv) _

/-- For positive widths and π/4 < v ≤ π/2, Euclidean orthonormality gives
L858 in this model. There is no continuum completeness premise. -/
theorem packet_dual {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (P : ι → Polynomial ℂ)
    (ha : ∀ i, 0 < a i)
    (he : ∀ i j, (∫ t, pairingIntegrand 1 (a i) (a j) (P i) (P j) t) =
      if i = j then 1 else 0)
    {v : ℝ} (hv : Real.pi / 4 < v) (hw : v ≤ Real.pi / 2) (i j : ι) :
    (∫ t, pairingIntegrand (contour v) (a i) (a j) (P i) (P j) t) =
      if i = j then 1 else 0 := by
  rw [packet_preserved (ha i) (ha j) _ _ hv hw, he]

end Gaussian

/-! ### The inverse on a finite mode span

Ai:2020ptm, CPlimits.tex L827–829, L837–858, L868–882. A continued adjoint acts
as a complex-linear functional in its second argument. No pairing is assumed
outside the finite model. In particular no completeness or pole prescription
enters the calculation. -/

section FiniteModes

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Row index for adjoints, column index for modes. -/
def modeGram (u : ι → V) (l : ι → V →ₗ[ℂ] ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => l i (u j)

/-- L858 is exactly the criterion for the adjoints restricted to the mode span
to be the coordinate functionals of the continued basis. -/
theorem modeDual_iff [DecidableEq ι] {u : ι → V} (hu : LinearIndependent ℂ u)
    (l : ι → V →ₗ[ℂ] ℂ) :
    (∀ i, (l i).comp (Submodule.span ℂ (Set.range u)).subtype =
      (Module.Basis.span hu).coord i) ↔ modeGram u l = 1 := by
  have h (i j : ι) :
      (l i).comp (Submodule.span ℂ (Set.range u)).subtype (Module.Basis.span hu j) =
        (modeGram u l) i j := by
    rw [Module.Basis.span_apply]
    rfl
  constructor
  · intro he
    ext i j
    rw [← h, he, Module.Basis.coord_apply, Module.Basis.repr_self_apply,
      Matrix.one_apply]
    simp [eq_comm]
  · intro hg i
    apply (Module.Basis.span hu).ext
    intro j
    rw [h, hg, Matrix.one_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self_apply]
    simp [eq_comm]

variable [Fintype ι]

/-- Finite rank sum in L874–876, with actual eigenvalues d. -/
def modeSum (u : ι → V) (d : ι → ℂ) (l : ι → V →ₗ[ℂ] ℂ) : V →ₗ[ℂ] V :=
  ∑ i, (l i).smulRight ((d i)⁻¹ • u i)

theorem modeSum_mem (u : ι → V) (d : ι → ℂ) (l : ι → V →ₗ[ℂ] ℂ) (x : V) :
    modeSum u d l x ∈ Submodule.span ℂ (Set.range u) := by
  simp only [modeSum, LinearMap.sum_apply, LinearMap.smulRight_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ <|
    Submodule.smul_mem _ _ <| Submodule.subset_span (Set.mem_range_self i)

variable [DecidableEq ι] {u : ι → V} {d : ι → ℂ} {T : V →ₗ[ℂ] V}

/-- For independent eigenmodes with nonzero eigenvalues, L874–876 gives the
two-sided inverse on the selected span iff L858 holds. Here d can be either
the original eigenvalues or their negatives. -/
theorem modeSum_inverse_iff (hu : LinearIndependent ℂ u)
    (hd : ∀ i, d i ≠ 0) (hT : ∀ i, T (u i) = d i • u i)
    (l : ι → V →ₗ[ℂ] ℂ) :
    (∀ x ∈ Submodule.span ℂ (Set.range u),
      T (modeSum u d l x) = x ∧ modeSum u d l (T x) = x) ↔ modeGram u l = 1 := by
  constructor
  · intro h
    ext i j
    have hj := (h (u j) (Submodule.subset_span (Set.mem_range_self j))).1
    simp only [modeSum, LinearMap.sum_apply, LinearMap.smulRight_apply, map_sum,
      map_smul, hT, inv_smul_smul₀ (hd _)] at hj
    apply sub_eq_zero.mp
    refine Fintype.linearIndependent_iff.mp hu
      (fun k => modeGram u l k j - (1 : Matrix ι ι ℂ) k j) ?_ i
    simp [modeGram, sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, hj]
  · intro hg
    have hr (j : ι) : modeSum u d l (u j) = (d j)⁻¹ • u j := by
      have hl (i : ι) : l i (u j) = if i = j then 1 else 0 := by
        change modeGram u l i j = _
        rw [hg, Matrix.one_apply]
      simp [modeSum, LinearMap.sum_apply, hl, ite_smul]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simp [hr, hT, hd]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

/-- For independent eigenmodes with nonzero eigenvalues, coordinate functionals
on the span give an inverse even if the proposed Gram matrix is singular.
The extension of those functionals away from the span is arbitrary. -/
theorem modeInverse_exists (hu : LinearIndependent ℂ u)
    (hd : ∀ i, d i ≠ 0) (hT : ∀ i, T (u i) = d i • u i) :
    ∃ l : ι → V →ₗ[ℂ] ℂ, ∀ x ∈ Submodule.span ℂ (Set.range u),
      T (modeSum u d l x) = x ∧ modeSum u d l (T x) = x := by
  choose l hl using fun i => ((Module.Basis.span hu).coord i).exists_extend
  exact ⟨l, (modeSum_inverse_iff hu hd hT l).mpr ((modeDual_iff hu l).mp hl)⟩

/-- When the Gram matrix is invertible, its inverse acts on the adjoint
rows first. The reciprocal eigenvalues act on the resulting coordinates. -/
def correctedAdjoints (u : ι → V) (l : ι → V →ₗ[ℂ] ℂ) (i : ι) : V →ₗ[ℂ] ℂ :=
  ∑ j, (modeGram u l)⁻¹ i j • l j

theorem modeSum_gram_inverse (hu : LinearIndependent ℂ u)
    (hd : ∀ i, d i ≠ 0) (hT : ∀ i, T (u i) = d i • u i)
    (l : ι → V →ₗ[ℂ] ℂ) (hg : IsUnit (modeGram u l).det) :
    ∀ x ∈ Submodule.span ℂ (Set.range u),
      T (modeSum u d (correctedAdjoints u l) x) = x ∧
        modeSum u d (correctedAdjoints u l) (T x) = x := by
  apply (modeSum_inverse_iff hu hd hT _).mpr
  rw [← Matrix.nonsing_inv_mul (modeGram u l) hg]
  ext i j
  simp [modeGram, correctedAdjoints, LinearMap.sum_apply, Matrix.mul_apply]

/-- A one-dimensional eigenbasis with mode 2, its usual adjoint and eigenvalue
1. The uncorrected inverse sends 1 to 4. Inserting the Gram inverse restores 1. -/
theorem nonorthonormal_mode_test :
    let v : Unit → ℂ := fun _ => 2
    let l : Unit → ℂ →ₗ[ℂ] ℂ := fun _ => (2 : ℂ) • LinearMap.id
    let e : Unit → ℂ := fun _ => 1
    LinearIndependent ℂ v ∧ (∀ i, LinearMap.id (R := ℂ) (v i) = e i • v i) ∧
      modeGram v l () () = 4 ∧ modeSum v e l 1 = 4 ∧
      modeSum v e (correctedAdjoints v l) 1 = 1 := by
  intro v l e
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    cases i
    simpa [v, smul_eq_mul] using hg
  have hg : IsUnit (modeGram v l).det := by
    norm_num [Matrix.det_unique, modeGram, l, v]
  have hT (i : Unit) : LinearMap.id (R := ℂ) (v i) = e i • v i := by simp [e]
  have hmem : (1 : ℂ) ∈ Submodule.span ℂ (Set.range v) := by
    have h : (1 / 2 : ℂ) • v () = 1 := by norm_num [v, smul_eq_mul]
    rw [← h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self ()))
  refine ⟨hv, hT, ?_, ?_, (modeSum_gram_inverse hv (by simp [e]) hT l hg 1 hmem).1⟩
  · norm_num [modeGram, v, l]
  · norm_num [modeSum, LinearMap.sum_apply, v, e, l]

end FiniteModes

section ModeKernels

/- Each kernel identity carries the nonzero spectrum hypothesis needed
to interpret the reciprocal weights. The algebra alone also works with
Lean's totalized inverse, which erases the zero modes. -/
variable {ι : Type*} [Fintype ι]

/-- L876 at a pair of points, with p and q the mode and dual row values. -/
def modeKernel (d p q : ι → ℂ) : ℂ := ∑ i, (d i)⁻¹ * p i * q i

/-- Finite quadrature version of the integral operator in L874–876. The
weights belong to the measure in the second variable. -/
theorem modeKernel_action {X : Type*} [Fintype X] (w : X → ℂ) (u q : ι → X → ℂ)
    (d : ι → ℂ) (l : ι → (X → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ i f, l i f = ∑ y, q i y * f y * w y) (f : X → ℂ) (x : X)
    (_hd : ∀ i, d i ≠ 0) :
    modeSum u d l f x =
      ∑ y, modeKernel d (fun i => u i x) (fun i => q i y) * f y * w y := by
  simp only [modeSum, modeKernel, LinearMap.sum_apply, LinearMap.smulRight_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hl, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- L829, L844 and L880. Relative to the Euclidean operator `D̸ᴱ + m exp(iαγ⁵)` the
eigenvalue sign supplies the minus and the two principal roots supply c.
With the pulled-back measure c dt the kernel itself thus carries only a minus. -/
theorem modeKernel_pullback (d p q : ι → ℂ) (c : ℂ)
    (_hd : ∀ i, d i ≠ 0) :
    modeKernel (fun i => -d i) (fun i => root c * p i) (fun i => root c * q i) =
      -c * modeKernel d p q := by
  unfold modeKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inv_neg]
  linear_combination -(d i)⁻¹ * p i * q i * root_sq c

/-- At the level of weights only, the momentum Jacobian dκ = c⁻¹ dk
cancels the time Jacobian. This does not deform any continuum integral. -/
theorem modeKernel_momentum_weight (d p q : ι → ℂ) {c : ℂ} (hc : c ≠ 0)
    (_hd : ∀ i, d i ≠ 0) :
    modeKernel (fun i => -d i) p q = -c * (c⁻¹ * modeKernel d p q) := by
  simp [modeKernel, hc, ← mul_assoc, ← Finset.sum_neg_distrib]

open MeasureTheory

/-- Kernel action on the time line for a finite sum. For each tested f the
adjoint pairings must exist as Lebesgue integrals. -/
theorem modeKernel_integral (u q : ι → ℝ → ℂ) (d : ι → ℂ) (f : ℝ → ℂ)
    (hi : ∀ i, Integrable (fun y => q i y * f y)) (x : ℝ)
    (_hd : ∀ i, d i ≠ 0) :
    (∫ y : ℝ, modeKernel d (fun i => u i x) (fun i => q i y) * f y) =
      ∑ i, (d i)⁻¹ * u i x * (∫ y, q i y * f y) := by
  simp only [modeKernel, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro i _
    exact ((hi i).const_mul (u i x)).const_mul (d i)⁻¹

end ModeKernels

def operator_zero_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-21"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.operator_zero"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 545
    lineEnd := 562
    latexLabel := some "Dirac:massive"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def rotated_clifford_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.rotated_clifford"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 816
    lineEnd := 823
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def operator_map_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.operator_map"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 812
    lineEnd := 823
    latexLabel := some "eq:Diraccont"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def continued_block_roots_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-26"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.continued_block_roots"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 832
    lineEnd := 835
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def adjoint_discrete_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.adjoint_discrete"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 841
    lineEnd := 844
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def adjoint_continuum_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#DEF-05"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.adjoint_continuum"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 846
    lineEnd := 854
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def packet_domain_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.packet_domain"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 855
    lineEnd := 865
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def analytic_transport_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.analytic_transport"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 856
    lineEnd := 856
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def packet_dual_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#ASSUMP-10"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.packet_dual"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 855
    lineEnd := 865
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def modeSum_inverse_iff_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-27"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.modeSum_inverse_iff"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 868
    lineEnd := 877
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

def modeKernel_pullback_provenance : ProvenanceRecord where
  registryId := "Ai:2020ptm#EQ-27"
  leanDecl := "LeanHEP.Topics.StrongCP.Extensions.T001_106.modeKernel_pullback"
  kind := .extension
  source := {
    inspireKey := "Ai:2020ptm"
    arxivEprint := "2001.07152v5"
    file := "CPlimits.tex"
    lineStart := 874
    lineEnd := 882
    latexLabel := some "eq:Scontinuation"
  }
  signedBy := ⟨"philip-soerensen-physics", "GPT-6.3-Astra", .ultra⟩

end
end LeanHEP.Topics.StrongCP.Extensions.T001_106
