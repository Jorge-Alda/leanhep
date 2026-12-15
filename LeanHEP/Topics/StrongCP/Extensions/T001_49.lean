/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Common.Provenance
import LeanHEP.Topics.StrongCP.Extensions.T001_38

/-!
# Squaring the shifted momentum in one derivation direction (T001-49)

In T001-38, `P_κ = −i D − κ (D W)` models the rescaled electric field in
Ai:2024vfa#EQ-08 (arXiv:2403.00747v1, torus.tex L314–321). We compute
the conjugation in EQ-12 (L484–492) for `a P_κ² + V`, where V acts by
multiplication. The Leibniz calculation retains both mixed terms and the
derivative of D W. A test on one input can miss a residual shift.

The algebra assumes a derivation on the whole space and a unit satisfying
`IsPhase`. For the functional Hamiltonian one would still need a common
domain stable under both phase multipliers, the derivatives and the potential,
the functional identity for D W, and a definition of the coincident second
derivative and the sum or integral over directions. This model establishes
neither unitarity nor self-adjointness. As in T001-38, the multiplication
commutator models only the algebraic part of Ai:2024cnp#EQ-16
(arXiv:2404.16026v2, reply_to_recents.tex L120–123).

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.MomentumShift

open Complex

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {D : Derivation ℂ A A} {W : A} {c : ℂ} {E : Aˣ}

/-- Composition in a single direction, including the action on the inner coefficient. -/
def momentumSquare (D : Derivation ℂ A A) (W : A) (κ : ℂ) (Ψ : A) : A :=
  shiftedMomentum D W κ (shiftedMomentum D W κ Ψ)

/-- Insert the identity between the two first-order operators. -/
theorem conj_momentumSquare (hE : IsPhase D W c E) (κ : ℂ) (Ψ : A) :
    (↑E⁻¹ : A) * momentumSquare D W κ ((E : A) * Ψ) = momentumSquare D W (κ - c) Ψ := by
  unfold momentumSquare
  rw [← E.mul_inv_cancel_left (shiftedMomentum D W κ ((E : A) * Ψ)),
    conj_shiftedMomentum hE, conj_shiftedMomentum hE]

/-- Independently expand the composition by Leibniz, before choosing a phase. -/
theorem momentumSquare_expand (D : Derivation ℂ A A) (W : A) (κ : ℂ) (Ψ : A) :
    momentumSquare D W κ Ψ =
      -D (D Ψ) + (I * κ) • (D (D W) * Ψ) +
        (2 * I * κ) • (D W * D Ψ) + κ ^ 2 • (D W ^ 2 * Ψ) := by
  unfold momentumSquare shiftedMomentum
  simp only [map_sub, Derivation.map_smul, Derivation.leibniz, smul_eq_mul]
  simp only [Algebra.smul_def, map_neg, map_mul, map_pow, map_ofNat]
  have hI : algebraMap ℂ A I ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
  linear_combination D (D Ψ) * hI

/-- An arbitrary multiplication potential is unchanged, with any kinetic prefactor. -/
theorem conj_square_add_potential (hE : IsPhase D W c E) (κ a : ℂ) (V Ψ : A) :
    (↑E⁻¹ : A) * (a • momentumSquare D W κ ((E : A) * Ψ) + V * ((E : A) * Ψ)) =
      a • momentumSquare D W (κ - c) Ψ + V * Ψ := by
  rw [mul_add, mul_smul_comm, conj_momentumSquare hE, mul_left_comm _ V,
    E.inv_mul_cancel_left]

/-- Choosing the matching phase eliminates the shift, including its derivative. -/
theorem conj_matching_square (hE : IsPhase D W c E) (a : ℂ) (V Ψ : A) :
    (↑E⁻¹ : A) * (a • momentumSquare D W c ((E : A) * Ψ) + V * ((E : A) * Ψ)) =
      a • (-D (D Ψ)) + V * Ψ := by
  rw [conj_square_add_potential hE, sub_self, momentumSquare_expand]
  simp

/-- A single test cannot detect the shift if its input annihilates D W. -/
theorem conj_first_order_at_iff (hE : IsPhase D W c E) (κ : ℂ) (Ψ : A) :
    (↑E⁻¹ : A) * shiftedMomentum D W κ ((E : A) * Ψ) = (-I) • D Ψ ↔
      κ = c ∨ D W * Ψ = 0 := by
  rw [conj_shiftedMomentum hE, shiftedMomentum, sub_eq_self, smul_eq_zero, sub_eq_zero]

/-- Testing on the unit gives the sharp operator criterion, also when D W vanishes. -/
theorem conj_first_order_iff (hE : IsPhase D W c E) (κ : ℂ) :
    (∀ Ψ : A, (↑E⁻¹ : A) * shiftedMomentum D W κ ((E : A) * Ψ) = (-I) • D Ψ) ↔
      κ = c ∨ D W = 0 := by
  constructor
  · intro h
    simpa using (conj_first_order_at_iff hE κ 1).mp (h 1)
  · intro h Ψ
    exact (conj_first_order_at_iff hE κ Ψ).mpr (h.imp_right fun hW => by rw [hW, zero_mul])

/-- Exact error test for the square at one input. After conjugation use `r = κ - c`. -/
theorem momentumSquare_at_iff (D : Derivation ℂ A A) (W : A) (r : ℂ) (Ψ : A) :
    momentumSquare D W r Ψ = -D (D Ψ) ↔
      r = 0 ∨ (2 * I) • (D W * D Ψ) + (I • D (D W) + r • (D W ^ 2)) * Ψ = 0 := by
  have diff : momentumSquare D W r Ψ - (-D (D Ψ)) =
      r • ((2 * I) • (D W * D Ψ) + (I • D (D W) + r • (D W ^ 2)) * Ψ) := by
    rw [momentumSquare_expand]
    simp only [Algebra.smul_def, map_mul, map_pow]
    ring
  rw [← sub_eq_zero, diff, smul_eq_zero]

/-- On the whole algebra a nonzero residual shift can be invisible to the square
only when D W annihilates the image of D and its own derivative vanishes.
In particular, testing on W then gives (D W)² = 0. No reducedness is assumed. -/
theorem conj_square_iff (hE : IsPhase D W c E) (κ : ℂ) :
    (∀ Ψ : A, (↑E⁻¹ : A) * momentumSquare D W κ ((E : A) * Ψ) = -D (D Ψ)) ↔
      κ = c ∨ (D (D W) = 0 ∧ ∀ Ψ : A, D W * D Ψ = 0) := by
  simp only [conj_momentumSquare hE, momentumSquare_at_iff, sub_eq_zero]
  by_cases heq : κ = c
  · simp [heq]
  simp only [heq, false_or]
  constructor
  · intro h
    have h₁ := h 1
    simp only [Derivation.map_one_eq_zero, mul_zero, smul_zero, zero_add, mul_one] at h₁
    have hD (Ψ : A) : D W * D Ψ = 0 := by
      have hΨ := h Ψ
      rw [h₁, zero_mul, add_zero, smul_eq_zero] at hΨ
      exact hΨ.resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
    rw [sq, hD W, smul_zero, add_zero, smul_eq_zero] at h₁
    exact ⟨h₁.resolve_left I_ne_zero, hD⟩
  · rintro ⟨h₂, hD⟩ Ψ
    simp [h₂, hD, sq]

/-- In a direction where W is constant, every allowed phase and every shift work. -/
theorem conj_square_of_deriv_eq_zero (hE : IsPhase D W c E) (hW : D W = 0)
    (κ : ℂ) (Ψ : A) :
    (↑E⁻¹ : A) * momentumSquare D W κ ((E : A) * Ψ) = -D (D Ψ) :=
  (conj_square_iff hE κ).mpr (Or.inr (by simp [hW])) Ψ

end Algebra

section Example

open PowerSeries

/-- For W = X, a residual shift of 2 changes the first-order eigenvalue of
exp(iX) from 1 to −1. Its square agrees on this nonconstant input, yet differs
on the unit. This is a test of the residual operator after conjugation. -/
theorem nonconstant_square_test :
    let D := derivative (R := ℂ)
    let Ψ := expAX I
    D Ψ ≠ 0 ∧ shiftedMomentum D X 2 Ψ ≠ shiftedMomentum D X 0 Ψ ∧
      momentumSquare D X 2 Ψ = -D (D Ψ) ∧ momentumSquare D X 2 1 ≠ -D (D 1) := by
  have hΨ : expAX I ≠ 0 := (isUnit_expAX I).ne_zero
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [derivative_expAX]
    exact smul_ne_zero I_ne_zero hΨ
  · simp only [shiftedMomentum, derivative_X, one_mul, zero_smul, sub_zero, ne_eq,
      sub_eq_self]
    exact smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hΨ
  · rw [momentumSquare_at_iff]
    right
    rw [derivative_X, derivative_one, one_mul, derivative_expAX, smul_smul, mul_assoc,
      I_mul_I]
    simp
  · rw [Ne, momentumSquare_at_iff]
    simp

/-- For W = X² and unit input, the constant term comes entirely from D(D W).
This detects omission of that term even though D W vanishes at X = 0. -/
theorem quadratic_coefficient_test (κ : ℂ) :
    constantCoeff (momentumSquare (derivative (R := ℂ)) (X * X) κ 1) = 2 * I * κ := by
  rw [momentumSquare_expand]
  simp [Derivation.leibniz, smul_eq_mul, constantCoeff_smul]
  ring

end Example

/-- One-direction algebraic extension of the Hamiltonian change of basis. -/
def momentumSquare_provenance : ProvenanceRecord where
  registryId := "Ai:2024vfa#EQ-12"
  leanDecl := "LeanHEP.Topics.StrongCP.MomentumShift.conj_matching_square"
  kind := .extension
  source := {
    inspireKey := "Ai:2024vfa"
    arxivEprint := "2403.00747v1"
    file := "torus.tex"
    lineStart := 484
    lineEnd := 492
    latexLabel := some "H:prime"
  }
  signedBy := ⟨"arossia94", "gpt-6.3-astra", .unknown⟩

end LeanHEP.Topics.StrongCP.MomentumShift
