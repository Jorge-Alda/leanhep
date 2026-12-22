/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_109

/-!
# Concrete witnesses and boundary checks for finite chiral block determinants

R001-109, auditing T001-109 for Ai:2020ptm (`CPlimits.tex` L719–755, L959–973, L1375–1381,
L1772–1790; `Ai:2020ptm#EQ-24`, `#EQ-28`, `#ASSUMP-06`, `#DEF-02`).
Signed by @Jorge-Alda | model: gemini-4-neon | effort: high.

We verify concrete non-vacuous instances and boundary conditions across all parts of T001-109:
1. Unequal blocks `a = 1, b = 2` (`b - a = 1`, `a + b = 3` odd) at `m = 3 > 0`, `α = π / 3`:
   - `W = !![2, 0]` (full rank, `dim ker Wᴴ = 0`, `dim ker W = 1`, not separately asserted in the
     theorem): `det(gram W 3) = 13`, `det(-block W (mass 3 (π/3))) = -39 exp(iπ/3)`, while
     `m = -3 < 0` flips the overall sign to `+39 exp(iπ/3)` (showing that `m < 0` breaks the L748
     sign at odd `a + b`, so `m ≥ 0` is necessary for the L748 identity and `m > 0` when
     requiring a nonzero determinant).
   - Zero matrix `W = 0` (`rank = 0`, `dim ker Wᴴ = 1`, `dim ker W = 2`, so an extra
     opposite-chirality zero-mode pair is present): `det(-block 0 (mass 3 (π/3))) = -27 exp(iπ/3)`
     still carries the L748 phase `-exp(iπ/3) |det|`, `kernelGrading_trace = 1`, and
     `log_deriv` yields `i`.
2. Massless (`m = 0`) invertibility boundary: unequal-block witness `W = !![2, 0]` (`a = 1, b = 2`)
   has vanishing determinant (illustrating `T001_109.block_zero_det_ne_zero_iff`); matched blocks
   (`a = b = 2`) vanish for singular `W = !![1, 0; 0, 0]` and equal `4 ≠ 0` for invertible
   `W = !![1, 1; 0, 2]`.
3. Determinant ratio to a balanced reference `V = !![1]` (`c = 1`): denominator equals `10 ≠ 0`
   at `m = 3`, and the ratio equals `-exp(iπ/3) * (39 / 10)`.
4. General non-diagonal, non-normal `2×2` flavour matrix `M = !![I, 1; 0, 2]` (`det M = 2i`):
   `det(flavourBlock W M) ≠ 0` with phase `π / 2` in `Real.Angle` for `W = !![1, 0]` (`a = 1, b = 2`);
   for singular `Msing = !![1, 0; 0, 0]`, `det(flavourBlock W Msing) = 0` when `a = 1 ≠ 2 = b`,
   whereas for matched blocks `a = b = 1` with `W₁ = !![2]`, `det(flavourBlock W₁ Msing) = 20 ≠ 0`
   (confirming necessity of `a ≠ b` in `flavourBlock_det_zero_of_singular`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_109

noncomputable section

open Complex Matrix
open LeanHEP.Topics.StrongCP.Extensions.T001_109

/-- Concrete unequal-block witness (`a = 1, b = 2`, `W = !![2, 0]`, `m = 3`, `α = π / 3`):
verifies `det(gram W 3) = 13`, the L748 phase `-39 exp(iπ/3)` at `m = 3 > 0`, and the
exact sign flip `+39 exp(iπ/3)` at `m = -3 < 0`. -/
theorem witness_unequal_block_and_neg_mass :
    let W : Matrix (Fin 1) (Fin 2) ℂ := !![(2 : ℂ), 0]
    let α : ℝ := Real.pi / 3
    (Extensions.T001_109.gram W 3).det = 13 ∧
    (block W (mass 3 α)).det = 39 * Complex.exp ((α : ℂ) * I) ∧
    (-(block W (mass 3 α))).det = -39 * Complex.exp ((α : ℂ) * I) ∧
    (-(block W (mass (-3) α))).det = 39 * Complex.exp ((α : ℂ) * I) := by
  intro W α
  have hgram : (Extensions.T001_109.gram W 3).det = 13 := by
    rw [Matrix.det_fin_one]
    simp [Extensions.T001_109.gram, W, Matrix.vecMul, dotProduct, Fin.sum_univ_two, map_ofNat]
    norm_num
  have hdet3 : (block W (mass 3 α)).det = 39 * Complex.exp ((α : ℂ) * I) := by
    rw [det_mass W (by norm_num : (3 : ℝ) ≠ 0) α, hgram]
    push_cast
    ring_nf
  have hneg3 : (-(block W (mass 3 α))).det = -39 * Complex.exp ((α : ℂ) * I) := by
    rw [det_minus, hdet3]
    norm_num
  have hnegm : (-(block W (mass (-3) α))).det = 39 * Complex.exp ((α : ℂ) * I) := by
    rw [det_minus, neg_mass W (by norm_num : (3 : ℝ) ≠ 0) α, hdet3]
    norm_num
  exact ⟨hgram, hdet3, hneg3, hnegm⟩

/-- Extra opposite-chirality zero-mode pair witness (`a = 1, b = 2`, `W = 0`, `m = 3`, `α = π / 3`):
`ker Wᴴ` has dimension `1` and `ker W` has dimension `2` (`n_+ + n_- = 3`, `n_+ - n_- = 1`),
yet `det(-block 0 (mass 3 α)) = -27 exp(iα)` preserves the L748 phase `-exp(iα) |det|`,
`kernelGrading_trace = 1`, and the angular logarithmic derivative equals `i`. -/
theorem witness_extra_zero_mode_pair :
    let W0 : Matrix (Fin 1) (Fin 2) ℂ := 0
    let α : ℝ := Real.pi / 3
    Module.finrank ℂ (LinearMap.ker W0ᴴ.mulVecLin) = 1 ∧
    Module.finrank ℂ (LinearMap.ker W0.mulVecLin) = 2 ∧
    LinearMap.trace ℂ _ (kernelGrading W0) = 1 ∧
    (-(block W0 (mass 3 α))).det = -27 * Complex.exp ((α : ℂ) * I) ∧
    deriv (fun t => (block W0 (mass 3 t)).det) α / (block W0 (mass 3 α)).det = I := by
  intro W0 α
  have hrank : W0.rank = 0 := by simp [W0]
  have hnull := block_zero_nullities W0
  rw [hrank] at hnull
  have hgram0 : (Extensions.T001_109.gram W0 3).det = 9 := by
    rw [Matrix.det_fin_one]
    simp [Extensions.T001_109.gram, W0]
    norm_num
  have hdet0 : (block W0 (mass 3 α)).det = 27 * Complex.exp ((α : ℂ) * I) := by
    rw [det_mass W0 (by norm_num : (3 : ℝ) ≠ 0) α, hgram0]
    push_cast
    ring_nf
  have hne0 : (block W0 (mass 3 α)).det ≠ 0 := det_mass_ne W0 (by norm_num : (3 : ℝ) ≠ 0) α
  refine ⟨hnull.1, hnull.2, ?_, ?_, ?_⟩
  · rw [kernelGrading_trace W0]; norm_num
  · rw [det_minus, hdet0]; norm_num
  · rw [log_deriv W0 3 α hne0, trace_inverse_axial W0 _ hne0]; norm_num

/-- Massless (`m = 0`) invertibility boundary witnesses:
unequal-block `W = !![2, 0]` (`a = 1, b = 2`) has determinant `0`; matched `2×2` blocks have
determinant `0` for singular `W = !![1, 0; 0, 0]` and `4 ≠ 0` for invertible `W = !![1, 1; 0, 2]`. -/
theorem witness_massless_boundary :
    (block (!![(2 : ℂ), 0] : Matrix (Fin 1) (Fin 2) ℂ) 0).det = 0 ∧
    (block (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0).det = 0 ∧
    (block (!![(1 : ℂ), 1; 0, 2] : Matrix (Fin 2) (Fin 2) ℂ) 0).det = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    exact absurd ((block_zero_det_ne_zero_iff _).mp h).1 (by decide)
  · rw [block_zero_det, Matrix.det_fin_two]
    norm_num
  · rw [block_zero_det, Matrix.det_fin_two]
    norm_num

/-- Concrete determinant ratio witness (`a = 1, b = 2, c = 1`, `W = !![2, 0]`, `V = !![1]`,
`m = 3 > 0`, `α = π / 3`): denominator is `10 ≠ 0` and ratio equals `-exp(iπ/3) * (39 / 10)`. -/
theorem witness_det_ratio :
    let W : Matrix (Fin 1) (Fin 2) ℂ := !![(2 : ℂ), 0]
    let V : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
    let α : ℝ := Real.pi / 3
    (-(block V (mass 3 α))).det = 10 ∧
    (-(block W (mass 3 α))).det / (-(block V (mass 3 α))).det =
      -Complex.exp ((α : ℂ) * I) * (39 / 10 : ℂ) := by
  intro W V α
  have hVgram : (Extensions.T001_109.gram V 3).det = 10 := by
    rw [Matrix.det_fin_one]
    simp [Extensions.T001_109.gram, V, Matrix.vecMul, dotProduct]
    norm_num
  have hVdet : (block V (mass 3 α)).det = 10 := by
    rw [det_mass V (by norm_num : (3 : ℝ) ≠ 0) α, hVgram]
    norm_num
  have hVneg : (-(block V (mass 3 α))).det = 10 := by
    rw [det_minus, hVdet]
    norm_num
  have hWneg := witness_unequal_block_and_neg_mass.2.2.1
  refine ⟨hVneg, ?_⟩
  rw [hWneg, hVneg]
  ring

/-- Concrete non-diagonal, non-normal `2×2` flavour matrix witness (`M = !![I, 1; 0, 2]`,
`det M = 2i`) and singular `M_sing = !![1, 0; 0, 0]`:
1. With `a = 1, b = 2` and `W = !![1, 0]`, `det(flavourBlock W M) ≠ 0` and its `Real.Angle`
   argument is `π / 2`.
2. With singular `M_sing`, `det(flavourBlock W M_sing) = 0` for `a = 1 ≠ 2 = b`, whereas for
   matched blocks `a = b = 1` and `W₁ = !![2]`, `det(flavourBlock W₁ M_sing) = 20 ≠ 0`. -/
theorem witness_general_flavour :
    let W : Matrix (Fin 1) (Fin 2) ℂ := !![(1 : ℂ), 0]
    let W1 : Matrix (Fin 1) (Fin 1) ℂ := !![(2 : ℂ)]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![I, 1; 0, 2]
    let Msing : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    (flavourBlock W M).det ≠ 0 ∧
    (Complex.arg (flavourBlock W M).det : Real.Angle) = ((Real.pi / 2 : ℝ) : Real.Angle) ∧
    (flavourBlock W Msing).det = 0 ∧
    (flavourBlock W1 Msing).det = 20 := by
  intro W W1 M Msing
  have hMdet : M.det = 2 * I := by
    rw [Matrix.det_fin_two]
    simp [M]
    ring
  have hMne : M.det ≠ 0 := by
    rw [hMdet]
    exact mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hMsing : Msing.det = 0 := by
    rw [Matrix.det_fin_two]
    simp [Msing]
  have harg : Complex.arg M.det = Real.pi / 2 := by
    rw [hMdet, show (2 : ℂ) * I = ((2 : ℝ) : ℂ) * I by norm_num,
      Complex.arg_ofReal_mul (by norm_num : (0 : ℝ) < 2) I, Complex.arg_I]
  have hW1 : (flavourBlock W1 Msing).det = 20 := by
    rw [flavourBlock_det_of_ge W1 Msing le_rfl]
    simp only [Nat.sub_self, pow_zero, one_mul]
    let e : Fin 1 × Fin 2 ≃ Fin 2 := Equiv.uniqueProd (Fin 2) (Fin 1)
    rw [← Matrix.det_submatrix_equiv_self e.symm (flavourGram W1 Msing), Matrix.det_fin_two]
    simp [e, flavourGram, W1, Msing, Matrix.kroneckerMap_apply, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num
  refine ⟨flavourBlock_det_ne_zero W M hMne, ?_, ?_, hW1⟩
  · rw [flavourBlock_det_phase W M hMne, harg]
    norm_num
  · exact flavourBlock_det_zero_of_singular W Msing (by decide) hMsing

end
end LeanHEP.Topics.StrongCP.Audits.R001_109
