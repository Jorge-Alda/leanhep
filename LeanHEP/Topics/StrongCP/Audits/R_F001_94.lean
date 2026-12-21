/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_94

/-!
# R-F001-94. A singular spinor coordinate and a genuine pole

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_94

open LeanHEP.Topics.StrongCP.Extensions.T001_94
open Complex Matrix

/-- At nonzero null momentum with mass components (2, −1), the principal root
is 1. The first printed column evaluates to zero under totalized division.
The second formula for the dual basis has denominator 4, and the spectral
sum gives a two-sided inverse with rational denominator −5. -/
theorem null_momentum_inverse :
    let k : Fin 4 → ℝ := ![1, 0, 0, 1]
    let B := (-5 : ℂ)⁻¹ • (kslash k + (2 : ℂ) • 1 + I • gamma5)
    kSq k = 0 ∧ sVal k (-1) = 1 ∧ fVec k (-1) 0 = 0 ∧
    uVec k (-1) 1 0 1 = 2 ∧ vVec k (-1) 1 0 1 = 1 / 2 ∧
    (∀ i j : Fin 4, ∑ a : Fin 4, vVec k (-1) 1 i a * uVec k (-1) 1 j a =
      if i = j then 1 else 0) ∧
    (-2 - I)⁻¹ • Pminus k (-1) 1 + (-2 + I)⁻¹ • Pplus k (-1) 1 = B ∧
    diracM k 2 (-1) * B = 1 ∧ B * diracM k 2 (-1) = 1 := by
  intro k B
  have hk : kSq k = 0 := by norm_num [k, kSq]
  have hs : sVal k (-1) = 1 := by
    norm_num [sVal, hk, csqrt]
  have hz : csqrt 0 = 0 := Complex.zero_cpow (by norm_num : (1 : ℂ) / 2 ≠ 0)
  have he : (1 : ℂ) ^ 2 = (((-1 : ℝ) ^ 2 - kSq k : ℝ) : ℂ) := by norm_num [hk]
  refine ⟨hk, hs, ?_, ?_, ?_, (biorth_resolution k 2 (-1) one_ne_zero he).1, ?_⟩
  · funext i
    fin_cases i <;> norm_num [fVec, hs, hz]
  · norm_num [uVec]
  · norm_num [vVec]
  · have h := resolvent_eq_inv k 2 (-1) one_ne_zero he (by norm_num [hk])
    norm_num [B, hk, sub_eq_add_neg] at h ⊢
    exact h

/-- At rest energy 5 and masses (4, 3) the nonzero root 4i still gives
projectors. The first one has trace two and annihilates M on the left,
so M has no right inverse. -/
theorem pole_no_right_inverse :
    let k : Fin 4 → ℝ := ![5, 0, 0, 0]
    let P := Pminus k 3 (4 * I)
    kSq k = 4 ^ 2 + 3 ^ 2 ∧ trace P = 2 ∧ P * diracM k 4 3 = 0 ∧
    ¬ ∃ B, diracM k 4 3 * B = 1 := by
  intro k P
  have hk : kSq k = 25 := by norm_num [k, kSq]
  obtain ⟨_, _, _, hzero, htr, _, hM⟩ := projector_properties k 4 3
    (show (4 : ℂ) * I ≠ 0 by simp) (by norm_num [hk, mul_pow, I_sq])
  have he : -((4 : ℝ) : ℂ) - I * (4 * I) = 0 := by
    rw [← mul_assoc, mul_comm I, mul_assoc, I_mul_I]
    norm_num
  have hp : P * diracM k 4 3 = 0 := by
    unfold P
    rw [← hM, he, zero_smul, zero_add, Matrix.mul_smul, hzero, smul_zero]
  refine ⟨by norm_num [hk], htr, hp, ?_⟩
  rintro ⟨B, hB⟩
  have hz : P = 0 := by rw [← mul_one P, ← hB, ← mul_assoc, hp, zero_mul]
  change trace P = 2 at htr
  norm_num [hz] at htr

end LeanHEP.Topics.StrongCP.Audits.R_F001_94
