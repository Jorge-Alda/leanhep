/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Audits.R001_171

/-!
# Full face matching for invertible transitions

For the face equation in `Ai:2024vfa#DEF-03` (`torus.tex` L192–196), the transition
depends on the three transverse coordinates. With differentiable unit-valued
transitions and the tangential equations fixed, the remaining equation is
equivalent to intertwining the two normal components.

The examples test the singular polynomial datum, a noncommuting matrix pair
with distinct face values, and the varying scalar transitions of T001-171.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_171

open LeanHEP.Topics.StrongCP.Extensions
open T001_152 T001_171
open scoped Matrix.Norms.Operator Real

noncomputable section

/-- Left cancellation recovers the normal equation without commuting any factors. -/
theorem full_iff_intertwines {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a b : Spacetime} {A : Fin 4 → Spacetime → R} {U : Fin 4 → Space → R}
    (hd : ∀ l, Differentiable ℝ (U l)) (hu : ∀ l y, IsUnit (U l y))
    (ht : FaceGlued a b A U) :
    GaugeFaceGluedAll a b A U ↔
      ∀ l y, U l y * A l (ins4 l (a l) y) = A l (ins4 l (b l) y) * U l y := by
  refine ⟨fun h => h.normal_intertwines, fun h => ⟨hd, hu, ht, ?_⟩⟩
  intro l y
  rw [mul_assoc, ← h l y, ← mul_assoc, T001_152.inv_mul (hu l) y, one_mul]

/-- The earlier example satisfies even the strict corner condition, yet no choice of
transitions gives full gauge matching for this field. -/
theorem singular_regression :
    FaceGluedAll 0 1 R001_171.polynomialPotential (fun _ _ => 0) ∧
    CocycleStrict 0 1 (fun _ _ => (0 : ℂ)) ∧
    ∀ U, ¬ GaugeFaceGluedAll 0 1 R001_171.polynomialPotential U := by
  obtain ⟨hm, hc⟩ := R001_171.singularTransitions
  exact ⟨hm, hc, fun U h => R001_171.noInvertibleTransitions U h.isUnit h.matching⟩

/-- The same determinant-one matrix acts on every face. -/
def turn : Mat := !![0, 1; -1, 0]

theorem turn_det : turn.det = 1 := by
  simp [turn, Matrix.det_fin_two]

theorem turn_anticommutes : turn * pauli3 = -(pauli3 * turn) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turn, pauli3, Matrix.mul_apply, Fin.sum_univ_two]

/-- Changing any coordinate from zero to one reverses the sign of every component. -/
def wave (_ : Fin 4) (x : Spacetime) : Mat :=
  (∏ i : Fin 4, (Real.cos (π * x i) : ℂ)) • pauli3

lemma wave_face (l j : Fin 4) (t : ℝ) (y : Space) :
    wave j (ins4 l t y) =
      ((Real.cos (π * t) : ℂ) * ∏ i : Fin 3, (Real.cos (π * y i) : ℂ)) • pauli3 := by
  unfold wave
  rw [Fin.prod_univ_succAbove _ l]
  simp [ins4]

lemma wave_intertwines (l j : Fin 4) (y : Space) :
    turn * wave j (ins4 l 0 y) = wave j (ins4 l 1 y) * turn := by
  simp [wave_face, turn_anticommutes]

/-- The constant transition has zero tangential derivative, so the same conjugation
works on the tangential and normal components. -/
theorem wave_glued : GaugeFaceGluedAll 0 1 wave (fun _ _ => turn) := by
  have hu : IsUnit turn := (Matrix.isUnit_iff_isUnit_det _).mpr (turn_det.symm ▸ isUnit_one)
  refine (full_iff_intertwines (fun _ => differentiable_const _) (fun _ _ => hu) ?_).2
    (fun l y => wave_intertwines l l y)
  intro l j y
  simp only [faceField, T001_152.gauge, T001_152.adjoint, leftLog, pd_const, mul_zero,
    smul_zero, add_zero, Pi.zero_apply, Pi.one_apply, T001_152.inv]
  rw [mul_assoc, ← wave_intertwines, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

/-- At the origin of each lower face the two normal values differ, and moving the
transition across the lower value changes the product. -/
theorem wave_noncommuting (l : Fin 4) :
    wave l (ins4 l 0 0) ≠ wave l (ins4 l 1 0) ∧
    turn * wave l (ins4 l 0 0) ≠ wave l (ins4 l 0 0) * turn := by
  constructor
  · intro h
    rw [wave_face, wave_face] at h
    have e := congrArg (fun M : Mat => M 0 0) h
    norm_num [pauli3] at e
  · intro h
    simp only [wave_face] at h
    have e := congrArg (fun M : Mat => M 0 1) h
    norm_num [pauli3, turn, Matrix.mul_apply, Fin.sum_univ_two] at e

/-- The scalar family also satisfies the normal equations. On faces 0 and 2
the normal field vanishes, and on faces 1 and 3 the transition is one. -/
theorem scalar_glued (m n : ℤ) :
    GaugeFaceGluedAll 0 1 (abelianPot m n) (abelianTrans m n) := by
  refine ⟨fun l => (contDiff_abelianTrans m n l).differentiable two_ne_zero,
    isUnit_abelianTrans m n, (abelian_constCurvature_vanBaal_witness m n).1, ?_⟩
  intro l y
  have h₁ (t : ℝ) : ins4 1 t y 0 = y 0 := rfl
  have h₃ (t : ℝ) : ins4 3 t y 2 = y 2 := rfl
  fin_cases l <;> simp [abelianPot, abelianTrans, T001_152.inv, h₁, h₃]

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_171
