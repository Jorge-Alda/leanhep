/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_83

/-!
# R-F001-83. A complex hopping pair and the sign of its Fourier symbol

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_83

open Real
open scoped ComplexConjugate InnerProductSpace lp
open LeanHEP.Topics.StrongCP.BlochBoundary
open LeanHEP.Topics.StrongCP.BlochBoundary.Extensions
open LeanHEP.Topics.StrongCP.BlochBoundary.SobolevAndFloquet

/-- The coefficient test gives existence, and the weak graph gives uniqueness
of the image under the negative second derivative. -/
theorem unique_weak_image {L : ℝ} (hL : 0 < L) (θ : ℝ) (f : IntervalL2 L) :
    InH2Bloch hL θ f ↔ ∃! g, weak (twist θ) (f, g) := by
  rw [inH2Bloch_iff_exists_weak hL θ f]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg, fun z hz => weak_single_valued hL _ f z g hz hg⟩
  · exact fun h => h.exists

/-- On the shift set {−1, 1}, coefficients 1+i at +1 and 1−i at −1 yield a
self-adjoint operator. Its real dispersion changes sign between π/2 and −π/2. -/
theorem complex_hopping :
    let s : Finset ℤ := {1, -1}
    let h := fun k : ℤ => 1 + (k : ℂ) * Complex.I
    let H := periodicLatticeOp s h
    let E := dispersion s h
    (∀ a b : ℓ²(ℤ, ℂ), ⟪H a, b⟫_ℂ = ⟪a, H b⟫_ℂ) ∧
    (∀ x, conj (E x) = E x) ∧
    E ((π / 2 : ℝ) : AddCircle (2 * π)) = -2 ∧
    E ((-(π / 2) : ℝ) : AddCircle (2 * π)) = 2 := by
  intro s h H E
  have hsym : ∀ k ∈ s, -k ∈ s ∧ h (-k) = conj (h k) := by
    intro k hk
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> norm_num [s, h]
  obtain ⟨hreal, hadj⟩ := periodicLatticeOp_selfAdjoint hsym
  have hE (x : AddCircle (2 * π)) :
      E x = (1 + Complex.I) * fourier 1 x + (1 - Complex.I) * conj (fourier 1 x) := by
    have hsum : E x = h 1 * fourier 1 x + h (-1) * fourier (-1) x := by
      simp [E, dispersion, s]
    rw [hsum, fourier_neg]
    simp [h, sub_eq_add_neg]
  have hF (x : ℝ) : fourier 1 (x : AddCircle (2 * π)) = Complex.exp (x * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  refine ⟨hadj, hreal, ?_, ?_⟩
  · rw [hE, hF, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    norm_num [Complex.ext_iff]
  · rw [hE, hF, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
        neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    norm_num [Complex.ext_iff]

end LeanHEP.Topics.StrongCP.Audits.R_F001_83
