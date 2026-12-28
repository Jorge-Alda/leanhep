/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_176

/-!
# Positive-angle eigenbasis in F001-176

For `0 < v ≤ π / 2` the eigenbasis gives a similarity to a diagonal matrix.
`rotSymbol_zero_not_diagonalizable` excludes a similarity of the same form at
angle zero when `p₀² - ‖p⃗‖² = m_I²` and `p ≠ 0`. The scalar symbols are
classified for the same positive angles. One momentum is followed from angle
zero through `(0, π / 2]`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_176

open LeanHEP.Topics.StrongCP.Extensions.T001_176
open Matrix

noncomputable section

/-- Similarity of a `4 × 4` complex matrix to a diagonal matrix. -/
def IsDiagSimilar (L : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∃ (S : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (d : Fin 4 → ℂ),
    (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * L * (↑S : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.diagonal d

/-- A matrix with a basis of eigenvectors is similar to a diagonal matrix. The
proof takes the eigenvectors as the columns of `S`. -/
theorem isDiagSimilar_of_eigenbasis {L : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∃ b : Module.Basis (Fin 4) ℂ (Fin 4 → ℂ), ∀ i, ∃ ξ : ℂ, L *ᵥ b i = ξ • b i) :
    IsDiagSimilar L := by
  obtain ⟨b, hb⟩ := h
  choose d hd using hb
  let e := Pi.basisFun ℂ (Fin 4)
  let S : (Matrix (Fin 4) (Fin 4) ℂ)ˣ :=
    ⟨e.toMatrix b, b.toMatrix e, e.toMatrix_mul_toMatrix_flip b,
      b.toMatrix_mul_toMatrix_flip e⟩
  have hLS : L * (S : Matrix (Fin 4) (Fin 4) ℂ) =
      (S : Matrix (Fin 4) (Fin 4) ℂ) * Matrix.diagonal d := by
    ext i j
    have hij := congrFun (hd j) i
    rw [Matrix.mul_diagonal]
    simpa [S, e, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Module.Basis.toMatrix_apply, mul_comm] using hij
  refine ⟨S, d, ?_⟩
  rw [Matrix.mul_assoc, hLS, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- For `0 < v ≤ π / 2` and real momentum and masses, the rotated symbol is
similar to a diagonal matrix. No mass or momentum is excluded. -/
theorem rotSymbol_isDiagSimilar (D : DiracMatrices) {v : ℝ} (hv0 : 0 < v)
    (hv1 : v ≤ Real.pi / 2) (mR mI : ℝ) (p : Fin 4 → ℝ) :
    IsDiagSimilar (rotSymbol D v mR mI p) :=
  isDiagSimilar_of_eigenbasis (rotSymbol_eigenbasis_of_pos_angle D v mR mI hv0 hv1 p)

/-- For `0 < v ≤ π / 2` the symbol is scalar exactly at zero momentum and zero
imaginary mass. -/
theorem rotSymbol_scalar_iff (D : DiracMatrices) {v : ℝ} (hv0 : 0 < v)
    (hv1 : v ≤ Real.pi / 2) (mR mI : ℝ) (p : Fin 4 → ℝ) :
    (∃ c : ℂ, rotSymbol D v mR mI p = c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ↔
      p = 0 ∧ mI = 0 := by
  constructor
  · rintro ⟨c, hc⟩
    have hB : rotB D v mI p = (c + (mR : ℂ)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      have h : rotB D v mI p = rotSymbol D v mR mI p + (mR : ℂ) • 1 := by
        simp [rotSymbol]
      rw [h, hc, add_smul]
    have htr : (rotB D v mI p).trace = 0 := by
      simp [rotB, rotSlash, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
        DiracMatrices.trace_g, DiracMatrices.trace_g5]
    have hc0 : c + (mR : ℂ) = 0 := by
      simpa [hB, Matrix.trace_smul, Matrix.trace_one] using htr
    have hsq := rotB_sq D v mI p
    rw [hB, hc0, zero_smul, zero_mul] at hsq
    have hΔ : rotDisc v mI p = 0 := by
      simpa using (congrFun (congrFun hsq 0) 0).symm
    exact (rotDisc_eq_zero_iff_of_pos_angle v mI hv0 hv1 p).mp hΔ
  · rintro ⟨rfl, rfl⟩
    exact ⟨-(mR : ℂ), by simp [rotSymbol, rotB, rotSlash]⟩

/-- At zero momentum and zero imaginary mass the discriminant vanishes, and with
Lean's `0⁻¹ = 0` the matrix `rotProj` with sign `+1` is not idempotent, for any
real angle. The idempotency in `rotSymbol_spectral_projectors` therefore does
not extend to this case. With `mR = 0` as well the symbol is the zero matrix. -/
theorem scalar_point (D : DiracMatrices) (v : ℝ) :
    rotProj D v 0 0 1 * rotProj D v 0 0 1 ≠ rotProj D v 0 0 1 ∧
    rotSymbol D v 0 0 0 = 0 := by
  have hP : rotProj D v 0 0 1 = ((1 : ℂ) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    simp [rotProj, rotB, rotSlash]
  refine ⟨fun h => ?_, by simp [rotSymbol, rotB, rotSlash]⟩
  rw [hP] at h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [Matrix.mul_apply, Matrix.one_apply] at h00

/-- At `p = (1, 0, 0, 0)` and `mI = 1` the symbol is not diagonalizable at
angle zero. At each angle in `(0, π / 2]` it is diagonalizable and not scalar.
In `rotSymbol_isDiagSimilar` the hypothesis `0 < v` therefore cannot be
weakened to `0 ≤ v`. -/
theorem angle_zero_contrast (D : DiracMatrices) (mR : ℝ) :
    let p : Fin 4 → ℝ := ![1, 0, 0, 0]
    ¬ IsDiagSimilar (rotSymbol D 0 mR 1 p) ∧
    ∀ v : ℝ, 0 < v → v ≤ Real.pi / 2 →
      IsDiagSimilar (rotSymbol D v mR 1 p) ∧
      ¬ ∃ c : ℂ, rotSymbol D v mR 1 p = c • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  intro p
  have hp : p ≠ 0 := fun h => by simpa [p] using congrFun h 0
  refine ⟨(rotSymbol_zero_not_diagonalizable D mR 1 p
    (by norm_num [spatialNormSq, p]) hp).2.2, fun v hv0 hv1 => ?_⟩
  exact ⟨rotSymbol_isDiagSimilar D hv0 hv1 mR 1 p,
    fun h => hp ((rotSymbol_scalar_iff D hv0 hv1 mR 1 p).mp h).1⟩

end

end LeanHEP.Topics.StrongCP.Audits.R_F001_176
