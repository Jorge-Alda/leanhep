/-
Copyright (c) 2026 LeanHEP Contributors. Released under Apache 2.0.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_164

/-!
# Finite-volume cancellation at angle π

Signed-By: @arossia94 | model: gpt-6.2-astra | effort: ultra
-/

noncomputable section

namespace LeanHEP.Topics.StrongCP.Audits.R001_164

open LeanHEP.Topics.StrongCP.Extensions.T001_164

/-- At cutoff one and angle π the two side sectors have the opposite phase to the central sector. -/
theorem one_cutoff_at_pi (P : ℕ) (β : ℝ) :
    ZTrunc P 1 β Real.pi = ((gVillainPer P β 0 - 2 * gVillainPer P β 1 : ℝ) : ℂ) := by
  have cells : Finset.Icc (-(1 : ℤ)) 1 = {-1, 0, 1} := by decide
  have phase : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm, Complex.exp_pi_mul_I]
  simp only [ZTrunc, Nat.cast_one, cells,
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton,
    ZVillainSector, gVillainPer_even, Int.cast_neg, Int.cast_one, Int.cast_zero,
    mul_neg, mul_one, mul_zero, Complex.exp_zero, Complex.exp_neg, phase,
    inv_neg, inv_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The finite partition sum can vanish at positive coupling although the full sum is
positive and the limiting Dirichlet kernel at the same cutoff is nonzero. -/
theorem finite_zero_with_nonzero_kernel :
    let β := Real.log 2 / Real.pi ^ 2
    0 < β ∧ ZTrunc 2 1 β Real.pi = 0 ∧
      0 < ZVillainPer 2 β Real.pi ∧ dirichletKernel 1 Real.pi = -1 := by
  let β := Real.log 2 / Real.pi ^ 2
  have hβ : 0 < β := div_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos Real.pi_pos)
  refine ⟨hβ, ?_, ZVillainPer_pos (by decide : 1 ≤ 2) hβ _, (ZTrunc_real_neg_at_N1_pi hβ).1⟩
  change ZTrunc 2 1 β Real.pi = 0
  have ratio := gVillainPer_ratio_eq_gaussian (by decide : 1 ≤ 2) hβ 1
  have exponent : 2 * Real.pi ^ 2 / (2 / β) = Real.log 2 := by
    dsimp [β]
    field_simp [Real.pi_ne_zero, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  norm_num only [Nat.cast_ofNat, Int.cast_one, one_pow, mul_one] at ratio
  rw [exponent, Real.exp_neg, Real.exp_log (by norm_num)] at ratio
  have mass := (div_eq_iff (gVillainPer_pos (by decide : 1 ≤ 2) hβ 0).ne').mp ratio
  rw [one_cutoff_at_pi]
  exact_mod_cast (show gVillainPer 2 β 0 - 2 * gVillainPer 2 β 1 = 0 by linarith)

end LeanHEP.Topics.StrongCP.Audits.R001_164
