import LeanHEP.Topics.StrongCP.Extensions.T001_176
import Mathlib.Data.Matrix.Block

/-!
# Scalar modes, defective modes and poles in T001-176

The scalar mode has four one-dimensional Jordan blocks. At real time a
nonzero square-zero part can coexist with a two-sided inverse. Conversely,
a distinct pair of spectral roots does not exclude a pole.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_176

open LeanHEP.Topics.StrongCP.Extensions.T001_176
open Matrix Filter Topology

noncomputable section

/-- The Hermitian matrix multiplying i vanishes here, while the Euclidean
symbol is the identity and hence equals its own Hermitian part. -/
theorem euclidean_scalar :
    euclidHerm diracWeyl 0 0 = 0 ∧ euclidSymbol diracWeyl 1 0 0 = 1 := by
  simp [euclidSymbol, euclidHerm]

/-- At zero momentum and zero imaginary mass the symbol is already diagonal.
Indexing the four coordinates by the second factor displays the four blocks. -/
theorem scalar_blocks (D : DiracMatrices) (v mR : ℝ) :
    (rotSymbol D v mR 0 0).submatrix (fun i : Fin 1 × Fin 4 => i.2)
      (fun i : Fin 1 × Fin 4 => i.2) =
    Matrix.blockDiagonal (fun _ : Fin 4 => Matrix.of fun _ _ : Fin 1 => -(mR : ℂ)) := by
  ext i j
  by_cases h : i.2 = j.2 <;>
    simp [rotSymbol, rotB, rotSlash, Matrix.blockDiagonal_apply, h]

/-- At a positive angle the massive scalar mode is invertible. Evaluating the
projector formula at this zero discriminant gives half the identity. -/
theorem scalar_at_half_pi :
    rotDisc (Real.pi / 2) 0 0 = 0 ∧ rotQuad (Real.pi / 2) 1 0 0 = -1 ∧
    rotSymbol diracWeyl (Real.pi / 2) 1 0 0 * rotInv diracWeyl (Real.pi / 2) 1 0 0 = 1 ∧
    rotProj diracWeyl (Real.pi / 2) 0 0 1 =
      ((1 : ℂ) / 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hq : rotQuad (Real.pi / 2) 1 0 0 = -1 := by norm_num [rotQuad, spatialNormSq]
  refine ⟨by norm_num [rotDisc, spatialNormSq], hq,
    (rotSymbol_mul_rotInv _ _ _ _ _ (by rw [hq]; norm_num)).1, ?_⟩
  simp [rotProj, rotB, rotSlash]

/-- For positive angles through π/2 the same unit time mode with both mass
components equal to one has a nonzero discriminant and an inverse. -/
theorem rotated_unit_mode {v : ℝ} (hv : 0 < v) (hv' : v ≤ Real.pi / 2) :
    let p : Fin 4 → ℝ := ![1, 0, 0, 0]
    rotDisc v 1 p ≠ 0 ∧ rotQuad v 1 1 p ≠ 0 ∧
    rotSymbol diracWeyl v 1 1 p * rotInv diracWeyl v 1 1 p = 1 ∧
    rotInv diracWeyl v 1 1 p * rotSymbol diracWeyl v 1 1 p = 1 := by
  intro p
  have hq := (rotQuad_ne_zero_of_pos_angle v 1 1 hv hv').1 (by norm_num) p
  refine ⟨?_, hq, rotSymbol_mul_rotInv _ _ _ _ _ hq⟩
  exact fun h => one_ne_zero ((rotDisc_eq_zero_iff_of_pos_angle v 1 hv hv' p).mp h).2

/-- Unit time momentum and both mass components equal to one give a defective
real-time symbol with a two-sided inverse. -/
theorem defective_but_invertible :
    let p : Fin 4 → ℝ := ![1, 0, 0, 0]
    let L := rotSymbol diracWeyl 0 1 1 p
    let U := rotInv diracWeyl 0 1 1 p
    rotDisc 0 1 p = 0 ∧ rotQuad 0 1 1 p = -1 ∧
    (¬ ∃ (S : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (d : Fin 4 → ℂ),
      (↑(S⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) * L * (↑S : Matrix (Fin 4) (Fin 4) ℂ) =
        Matrix.diagonal d) ∧ L * U = 1 ∧ U * L = 1 := by
  intro p L U
  have hp : p ≠ 0 := fun h => by simpa [p] using congrFun h 0
  have hq : rotQuad 0 1 1 p = -1 := by norm_num [rotQuad, spatialNormSq, p]
  exact ⟨by norm_num [rotDisc, spatialNormSq, p], hq,
    (rotSymbol_zero_not_diagonalizable diracWeyl 1 1 p (by norm_num [spatialNormSq, p]) hp).2.2,
    rotSymbol_mul_rotInv diracWeyl 0 1 1 p (by rw [hq]; norm_num)⟩

/-- With the same momentum and real mass but zero imaginary mass the
totalized inverse vanishes. A nonzero kernel vector has nonzero Dirac norm. -/
theorem pole_with_distinct_roots :
    let p : Fin 4 → ℝ := ![1, 0, 0, 0]
    rotDisc 0 0 p = 1 ∧ rotQuad 0 1 0 p = 0 ∧ rotInv diracWeyl 0 1 0 p = 0 ∧
    ∃ u : Fin 4 → ℂ, u ≠ 0 ∧ rotSymbol diracWeyl 0 1 0 p *ᵥ u = 0 ∧
      diracNorm diracWeyl u ≠ 0 := by
  intro p
  have hq : rotQuad 0 1 0 p = 0 := by norm_num [rotQuad, spatialNormSq, p]
  obtain ⟨u, hu, he, _, hn⟩ :=
    (diracNorm_ne_zero_of_above_mI diracWeyl 1 0 p (by norm_num [spatialNormSq, p])).2
  exact ⟨by norm_num [rotDisc, spatialNormSq, p], hq, by simp [rotInv, hq],
    u, hu, by simpa [p] using he, hn⟩

/-- Even on this single massive mode, no angle-independent operator bound
holds throughout the positive interval. -/
theorem no_uniform_inverse_bound :
    ∃ u : EuclideanSpace ℂ (Fin 4), u ≠ 0 ∧ ∀ C : ℝ,
      ∃ v : ℝ, 0 < v ∧ v ≤ Real.pi / 2 ∧
        C * ‖u‖ < ‖(WithLp.toLp 2
          (rotInv diracWeyl v 1 0 ![1, 0, 0, 0] *ᵥ u.ofLp) : EuclideanSpace ℂ (Fin 4))‖ := by
  obtain ⟨u, hu, hlim⟩ := torus_discrete_onshell_blowup diracWeyl
  refine ⟨u, hu, fun C => ?_⟩
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0, v < Real.pi / 2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < Real.pi / 2 by positivity))
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  obtain ⟨v, hv, hπ, hC⟩ :=
    (hpos.and (hsmall.and (hlim.eventually (eventually_gt_atTop (C * ‖u‖))))).exists
  exact ⟨v, hv, hπ.le, hC⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_176
