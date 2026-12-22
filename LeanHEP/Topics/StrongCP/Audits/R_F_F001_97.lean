/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_97

/-!
# R-F-F001-97. The printed Weyl matrices without a change of basis

F-F001-97 proves the ordering signs for the Euclidean matrices of
`Ai:2020ptm#DEF-04` by conjugating them to the continuation of `weylGamma`.
Here the same signs are derived in the printed basis itself, and the
rephasing claims are tested for each index and for every complex `z`.
Separately, for every real `c`, `bessel_family` gives functions that satisfy the
recurrence and initial data assumed in Part 1 of `T001_97`.

Signed-By: @arossia94 | model: claude-opus-5-6 | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F_F001_97

open Complex (I I_mul_I I_sq normSq normSq_eq_conj_mul_self)
open Matrix
open LeanHEP.Topics.StrongCP LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_97

noncomputable section

/-- `σ_m^E = (τ, i 1₂)` from `CPlimits.tex` L487, with indices 0, 1, 2, 3 for 1, 2, 3, 4. -/
def sigmaE : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliMat 0
  | 1 => pauliMat 1
  | 2 => pauliMat 2
  | 3 => I • 1

/-- `σ̄_m^E = (τ, -i 1₂)` from `CPlimits.tex` L487, with indices 0, 1, 2, 3 for 1, 2, 3, 4. -/
def sigmaBarE : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => pauliMat 0
  | 1 => pauliMat 1
  | 2 => pauliMat 2
  | 3 => -I • 1

/-- `sourceWeylE` is the block formula printed at `CPlimits.tex` L478–487. -/
theorem sourceWeylE_eq_printed (m : Fin 4) :
    sourceWeylE m = fromBlocks 0 (-I • sigmaE m) (I • sigmaBarE m) 0 := by
  fin_cases m <;> simp [sourceWeylE, sigmaE, sigmaBarE, smul_smul, I_mul_I]

/-- The mixed products `σ_m σ̄_n + σ_n σ̄_m` and `σ̄_m σ_n + σ̄_n σ_m` equal `2 δ_mn 1₂`. -/
theorem sigma_mixed_anticomm (m n : Fin 4) :
    sigmaE m * sigmaBarE n + sigmaE n * sigmaBarE m =
        (if m = n then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    sigmaBarE m * sigmaE n + sigmaBarE n * sigmaE m =
        (if m = n then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> ext r c <;> fin_cases m <;> fin_cases n <;> fin_cases r <;> fin_cases c <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
     simp [sigmaE, sigmaBarE, pauliMat, one_add_one_eq_two])

/-- The printed matrices satisfy the Euclidean Clifford relation of `CPlimits.tex` L475. -/
theorem sourceWeylE_clifford (m n : Fin 4) :
    sourceWeylE m * sourceWeylE n + sourceWeylE n * sourceWeylE m =
      (if m = n then (2 : ℂ) else 0) •
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  obtain ⟨h₁, h₂⟩ := sigma_mixed_anticomm m n
  rw [sourceWeylE_eq_printed, sourceWeylE_eq_printed, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_add, ← fromBlocks_one, fromBlocks_smul]
  congr 1
  · simpa [smul_smul, I_mul_I] using h₁
  · simp
  · simp
  · simpa [smul_smul, I_mul_I] using h₂

/-- The printed matrices are Hermitian. -/
theorem sourceWeylE_hermitian (m : Fin 4) : (sourceWeylE m)ᴴ = sourceWeylE m := by
  have hp (j : Fin 3) : (pauliMat j)ᴴ = pauliMat j := by
    ext r c
    rw [conjTranspose_apply]
    fin_cases j <;> fin_cases r <;> fin_cases c <;> simp [pauliMat]
  fin_cases m <;> simp [sourceWeylE, fromBlocks_conjTranspose, conjTranspose_smul, hp]

/-- The gamma matrices of `CPlimits.tex` L540, `γ⁰ = γ_4^E` and `γ^j = i γ_j^E`,
built from the printed Euclidean matrices. -/
def printedGamma : MinkowskiGamma (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) where
  g
    | 0 => sourceWeylE 3
    | 1 => I • sourceWeylE 0
    | 2 => I • sourceWeylE 1
    | 3 => I • sourceWeylE 2
  anticomm a b := by
    have h (m n : Fin 4) (u v : ℂ) :
        (u • sourceWeylE m) * (v • sourceWeylE n) + (v • sourceWeylE n) * (u • sourceWeylE m) =
          (u * v * if m = n then (2 : ℂ) else 0) •
            (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm v u, ← smul_add,
        sourceWeylE_clifford, smul_smul]
    fin_cases a <;> fin_cases b
    · simpa [eta] using h 3 3 1 1
    · simpa [eta] using h 3 0 1 I
    · simpa [eta] using h 3 1 1 I
    · simpa [eta] using h 3 2 1 I
    · simpa [eta] using h 0 3 I 1
    · simpa [eta] using h 0 0 I I
    · simpa [eta] using h 0 1 I I
    · simpa [eta] using h 0 2 I I
    · simpa [eta] using h 1 3 I 1
    · simpa [eta] using h 1 0 I I
    · simpa [eta] using h 1 1 I I
    · simpa [eta] using h 1 2 I I
    · simpa [eta] using h 2 3 I 1
    · simpa [eta] using h 2 0 I I
    · simpa [eta] using h 2 1 I I
    · simpa [eta] using h 2 2 I I

/-- The Euclidean continuation of `printedGamma` returns the printed matrices. -/
theorem printedGamma_gE (j : Fin 4) : printedGamma.gE j = sourceWeylE j := by
  fin_cases j <;> simp [MinkowskiGamma.gE, printedGamma, smul_smul, I_mul_I]

/-- The chiral matrix `γ⁵ = diag(-1₂, 1₂)` printed at `CPlimits.tex` L482–485. -/
def printedG5 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks (-1) 0 0 1

/-- In the printed basis the Euclidean product in the order 4, 1, 2, 3 is the printed `γ⁵`. -/
theorem sourceWeylE_time_first :
    sourceWeylE 3 * sourceWeylE 0 * sourceWeylE 1 * sourceWeylE 2 = printedG5 := by
  have h00 : pauliMat 0 * pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp [pauliMat]
  have h12 : pauliMat 1 * pauliMat 2 = I • pauliMat 0 := by
    ext r c
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
    fin_cases r <;> fin_cases c <;> simp [pauliMat]
  rw [mul_assoc (sourceWeylE 3 * sourceWeylE 0)]
  simp [sourceWeylE, printedG5, fromBlocks_multiply, h00, h12, smul_smul, I_mul_I]

/-- The two equalities at `CPlimits.tex` L542, tested in the printed basis.
The product `i γ⁰ γ¹ γ² γ³` equals the printed `γ⁵`. The Euclidean product in the
order 1, 2, 3, 4 equals its negative and therefore differs from it. -/
theorem printed_basis_signs :
    printedGamma.g5 = printedG5 ∧
    sourceWeylE 0 * sourceWeylE 1 * sourceWeylE 2 * sourceWeylE 3 = -printedG5 ∧
    sourceWeylE 0 * sourceWeylE 1 * sourceWeylE 2 * sourceWeylE 3 ≠ printedG5 := by
  have h5 : printedGamma.g5 = printedG5 := by
    rw [← sourceWeylE_time_first]
    simp [MinkowskiGamma.g5, printedGamma, smul_smul, I_mul_I]
  have hanti (n : Fin 4) (hn : n ≠ 3) :
      sourceWeylE n * sourceWeylE 3 = -(sourceWeylE 3 * sourceWeylE n) := by
    have h := sourceWeylE_clifford n 3
    simp only [hn, ↓reduceIte, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have h1234 : sourceWeylE 0 * sourceWeylE 1 * sourceWeylE 2 * sourceWeylE 3 = -printedG5 := by
    rw [← sourceWeylE_time_first, mul_assoc, hanti 2 (by decide), mul_neg, ← mul_assoc,
      mul_assoc (sourceWeylE 0), hanti 1 (by decide), mul_neg, ← mul_assoc,
      hanti 0 (by decide)]
    simp [mul_assoc]
  refine ⟨h5, h1234, fun h => ?_⟩
  rw [h1234] at h
  have he := congrArg (fun M => M (Sum.inr 0) (Sum.inr 0)) h
  norm_num [printedG5] at he

/-- One index is enough. For each `j` separately and `U = diag(1₂, z 1₂)`, the matrix
`U (sourceWeylE j) U†` equals the continued matrix `weylGamma.gE j` exactly when `z = i`. -/
theorem rephase_single_iff (j : Fin 4) (z : ℂ) :
    weylBlockDiag z * sourceWeylE j * (weylBlockDiag z)ᴴ = weylGamma.gE j ↔ z = I := by
  constructor
  · intro h
    have he (r c : Fin 2) := congrArg (fun M => M (Sum.inr r) (Sum.inl c)) h
    fin_cases j <;>
      simp [weylBlockDiag, sourceWeylE, weylGamma, MinkowskiGamma.gE, weylMat,
        fromBlocks_conjTranspose, fromBlocks_multiply] at he
    all_goals simpa [pauliMat] using he
  · rintro rfl
    exact (sourceWeylE_rephase_iff I).2 rfl j

/-- For `U = diag(1₂, -i 1₂)` and every `j`, `U (sourceWeylE j) U† = -weylGamma.gE j`. -/
theorem rephase_neg_I (j : Fin 4) :
    weylBlockDiag (-I) * sourceWeylE j * (weylBlockDiag (-I))ᴴ = -weylGamma.gE j := by
  fin_cases j <;> simp [weylBlockDiag, sourceWeylE, weylGamma, MinkowskiGamma.gE, weylMat,
    fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul, fromBlocks_neg,
    smul_smul, I_mul_I]

/-- For `U = diag(1₂, z 1₂)` and off-diagonal block matrices `A` and `B`,
`(U A U†) (U B U†) = |z|² A B`. -/
theorem conj_pair (z : ℂ) (a b c d : Matrix (Fin 2) (Fin 2) ℂ) :
    (weylBlockDiag z * fromBlocks 0 a b 0 * (weylBlockDiag z)ᴴ) *
        (weylBlockDiag z * fromBlocks 0 c d 0 * (weylBlockDiag z)ᴴ) =
      (normSq z : ℂ) • (fromBlocks 0 a b 0 * fromBlocks 0 c d 0) := by
  simp [weylBlockDiag, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul,
    smul_smul, normSq_eq_conj_mul_self, mul_comm]

/-- For every complex `z`, including `|z| ≠ 1`, the four matrices `U γ_j^E U†` with
`U = diag(1₂, z 1₂)` multiply in the order 1, 2, 3, 4 to `-|z|⁴ γ⁵`. No `z` in this
family gives `+γ⁵`. -/
theorem rephase_product (z : ℂ) :
    let c := fun j => weylBlockDiag z * sourceWeylE j * (weylBlockDiag z)ᴴ
    c 0 * c 1 * c 2 * c 3 = (-(normSq z : ℂ) ^ 2) • printedG5 ∧
    c 0 * c 1 * c 2 * c 3 ≠ printedG5 := by
  intro c
  have h : c 0 * c 1 * c 2 * c 3 = (-(normSq z : ℂ) ^ 2) • printedG5 := by
    have h01 : c 0 * c 1 = (normSq z : ℂ) • (sourceWeylE 0 * sourceWeylE 1) :=
      conj_pair z _ _ _ _
    have h23 : c 2 * c 3 = (normSq z : ℂ) • (sourceWeylE 2 * sourceWeylE 3) :=
      conj_pair z _ _ _ _
    rw [mul_assoc, h01, h23, smul_mul_smul_comm, ← mul_assoc, printed_basis_signs.2.1,
      smul_neg, neg_smul, pow_two]
  refine ⟨h, fun he => ?_⟩
  rw [h] at he
  have h1 := congrArg (fun M => (M (Sum.inr 0) (Sum.inr 0)).re) he
  simp [printedG5, ← Complex.ofReal_pow] at h1
  nlinarith [sq_nonneg (normSq z)]

/-- `U = diag(1₂, z 1₂)` satisfies `U γ⁵ U† = γ⁵` exactly when `|z| = 1`. -/
theorem rephase_g5_iff (z : ℂ) :
    weylBlockDiag z * weylGamma.g5 * (weylBlockDiag z)ᴴ = weylGamma.g5 ↔ normSq z = 1 := by
  have hz : z * (starRingEnd ℂ) z = 1 ↔ normSq z = 1 := by
    rw [Complex.mul_conj]
    exact_mod_cast Iff.rfl
  rw [weyl_gammaE_sign_witness.1, ← hz]
  constructor
  · intro h
    have he := congrArg (fun M => M (Sum.inr 0) (Sum.inr 0)) h
    simpa [weylBlockDiag, fromBlocks_conjTranspose, fromBlocks_multiply, mul_comm] using he
  · intro h
    simp [weylBlockDiag, fromBlocks_conjTranspose, fromBlocks_multiply, smul_smul, h,
      mul_comm ((starRingEnd ℂ) z)]

/-- At `z = i`, the value singled out by `sourceWeylE_rephase_iff`, `U γ⁵ U† = γ⁵`. -/
theorem rephase_I_g5 :
    weylBlockDiag I * weylGamma.g5 * (weylBlockDiag I)ᴴ = weylGamma.g5 :=
  (rephase_g5_iff I).2 Complex.normSq_I

/-- For every real `c`, the functions `g d w = I_d(2cw)` satisfy the recurrence of
`lattice_iteratedDeriv` and the initial data of `lattice_iteratedDeriv_zero`. -/
theorem bessel_family (c : ℝ) :
    let g : ℤ → ℝ → ℂ := fun d w => besselIC d ((2 * c * w : ℝ) : ℂ)
    (∀ (d : ℤ) (w : ℝ), HasDerivAt (g d) ((c : ℂ) * (g (d + 1) w + g (d - 1) w)) w) ∧
    ∀ d : ℤ, g d 0 = if d = 0 then 1 else 0 := by
  intro g
  have hg (d : ℤ) : g d = fun w : ℝ => ((besselI d (2 * c * w) : ℝ) : ℂ) := by
    funext w
    exact besselIC_ofReal d (2 * c * w)
  constructor
  · intro d w
    simp only [hg]
    refine (((besselI_deriv d (2 * c * w)).comp w
      ((hasDerivAt_id w).const_mul (2 * c))).ofReal_comp).congr_deriv ?_
    push_cast
    ring
  · intro d
    simp only [hg, mul_zero, GenFun.besselI_at_zero]
    split_ifs <;> simp

end
end LeanHEP.Topics.StrongCP.Audits.R_F_F001_97
