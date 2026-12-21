/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_95

/-!
# R-F001-95. Signed frequency and the order of the four coordinates

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_95

open LeanHEP.Topics.StrongCP.Extensions.T001_95
open Complex Matrix

/-- At negative frequency and negative imaginary mass the Hermitian norm
squared is positive while the plus column has a negative transpose pairing.
This tests the block beyond the positive frequencies summed at line 694. -/
theorem signed_frequency :
    let v := vPrinted (-3) (-4) true
    hdot v v = 5 / 3 ∧ bdot v v = -(5 / 3) ∧
    specSumPrinted (-3) 1 (-4) * blockA (-3) 1 (-4) = ((5 : ℂ) / 3) • 1 := by
  intro v
  have hw : (-3 : ℝ) ≠ 0 := by norm_num
  have hb : (-4 : ℝ) ≠ 0 := by norm_num
  have hR : Real.sqrt ((-3 : ℝ) ^ 2 + (-4) ^ 2) = 5 := by
    rw [show (-3 : ℝ) ^ 2 + (-4) ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hf, _, _, _, _, _, hn, _, _, hs, _⟩ := printed_v_properties (a := 1) hw hb
  have ht := (printed_v_unconj_defect hw hb).1
  rw [hf, hR] at hn hs
  rw [hR] at ht
  exact ⟨by simpa [v] using hn, by simpa [v, div_neg] using ht, by simpa using hs⟩

noncomputable section

/-- Matrices from CPlimits.tex lines 478–487. Index zero denotes source
coordinate 4. Indices 1, 2 and 3 retain their source labels. -/
def sourceGamma : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]
  | 1 => !![0, 0, 0, -I; 0, 0, -I, 0; 0, I, 0, 0; I, 0, 0, 0]
  | 2 => !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
  | 3 => !![0, 0, -I, 0; 0, 0, 0, I; I, 0, 0, 0; 0, -I, 0, 0]

/-- The basis phase in the extension preserves chirality. In the source
order (1,2,3,4) the Euclidean product is minus gamma5. -/
theorem source_basis :
    let U : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 1, -I, -I]
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Uᴴ * gamma5 * U = gamma5 ∧
    (∀ j, Uᴴ * sourceGamma j * U = gammaE j) ∧
    sourceGamma 1 * sourceGamma 2 * sourceGamma 3 * sourceGamma 0 = -gamma5 := by
  intro U
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, conjTranspose_apply, diagonal_apply, mul_apply, Fin.sum_univ_four,
        one_apply, Complex.I_mul_I]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, conjTranspose_apply, diagonal_apply, mul_apply, Fin.sum_univ_four,
        one_apply, Complex.I_mul_I]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, gamma5, conjTranspose_apply, diagonal_apply, mul_apply,
        Fin.sum_univ_four, Complex.I_mul_I]
  · intro j
    ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [U, sourceGamma, gammaE, conjTranspose_apply, diagonal_apply,
        mul_apply, Fin.sum_univ_four, Complex.I_mul_I]
  · rw [mul_assoc (sourceGamma 1 * sourceGamma 2)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sourceGamma, gamma5, mul_apply, Fin.sum_univ_four, Complex.I_mul_I]

/-- For E₁₄ = 1 and E₂₃ = −1 the reordered contraction has the upper
block 2τ₁. It kills the positive chiral subspace but is nonzero. -/
theorem opposite_duality :
    let F : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]
    let B := pauliProd F
    B = !![0, 2, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
    B ≠ 0 ∧ B * tens projPlus (1 : ℂ) = 0 := by
  intro F B
  have ha (j k : Fin 4) : F j k = -F k j := by
    fin_cases j <;> fin_cases k <;> norm_num [F]
  have hB : B = !![0, 2, 0, 0; 2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    unfold B
    rw [pauliProd_eq_six ha]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [tens, gammaE, F, mul_apply, Fin.sum_univ_four, mul_add, Complex.I_mul_I]
  refine ⟨hB, ?_, ?_⟩
  · intro hz
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M 0 1) hz
    norm_num [hB] at h
  · rw [hB]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      norm_num [tens, projPlus, gamma5, Matrix.one_apply]

end
end LeanHEP.Topics.StrongCP.Audits.R_F001_95
