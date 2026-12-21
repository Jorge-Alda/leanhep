/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_93

/-!
# R-F001-93. Zero base, vanishing denominator and finite-volume cancellation

Signed-By: @philip-soerensen-physics | model: GPT-6.3-Astra | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R_F001_93

open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Extensions.T001_81
open LeanHEP.Topics.StrongCP.Extensions.T001_93

/-- With shifts −1, 0, 1, only the middle term survives a zero base at
positive total volume. At zero total volume the order-one denominator
vanishes, so Lean assigns zero to the quotient for every base. -/
theorem three_shifts :
    let B : Fin 3 → ℂ := ![3, 2, 5]
    let m : Fin 3 → ℤ := ![-1, 0, 1]
    localRatio Finset.univ B m 0 1 1 1 = 2 ∧
    besselI 1 0 = 0 ∧ ∀ c : ℂ, localRatio Finset.univ B m c 1 0 0 = 0 := by
  intro B m
  have hz : besselI 1 0 = 0 := by simpa using besselI_at_zero 1
  refine ⟨?_, hz, fun c => ?_⟩
  · have hn := (besselI_pos_int 1 (by norm_num : (0 : ℝ) < 4)).ne'
    rw [localRatio_eq_neumann]
    norm_num [B, m, Fin.sum_univ_succ, hn]
  · rw [localRatio_eq_neumann]
    simp [hz]

/-- At d = 1, two equally weighted shifts −1, +1 with base one give their
limiting sum 2 at some fixed total X between 1/2 and 1. The +1 ratio is
strictly below one, so testing this combination cannot detect scaling. -/
theorem finite_two_shift_match :
    ∃ X : ℝ, 1 / 2 < X ∧ X < 1 ∧
      localRatio Finset.univ (fun _ : Fin 2 => 1) ![-1, 1] 1 1 (X / 2) (X / 2) = 2 ∧
      besselI 2 (2 * X) / besselI 1 (2 * X) < 1 := by
  let g := fun t => besselI 0 t + besselI 2 t - 2 * besselI 1 t
  have hc : Continuous g := ((besselI_continuous 0).add (besselI_continuous 2)).sub
    (continuous_const.mul (besselI_continuous 1))
  have h1 : 0 < g 1 := by
    have hr := besselI_recurrence_int 1 (by norm_num : (0 : ℝ) < 1)
    norm_num at hr
    unfold g
    linarith [besselI_pos_int 2 (by norm_num : (0 : ℝ) < 1)]
  have h2 : g 2 < 0 := by
    have ha := besselI_recurrence_int 1 (by norm_num : (0 : ℝ) < 2)
    have hb := besselI_recurrence_int 2 (by norm_num : (0 : ℝ) < 2)
    norm_num at ha hb
    unfold g
    linarith [besselI_pos_int 3 (by norm_num : (0 : ℝ) < 2)]
  obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' (by norm_num : (1 : ℝ) ≤ 2)
    hc.continuousOn ⟨h2, h1⟩
  have hp : 0 < t := lt_trans zero_lt_one ht.1
  have hn := besselI_pos_int 1 hp
  refine ⟨t / 2, by linarith [ht.1], by linarith [ht.2], ?_, ?_⟩
  · have hsum : besselI 0 t / besselI 1 t + besselI 2 t / besselI 1 t = 2 := by
      rw [← add_div, div_eq_iff hn.ne']
      exact sub_eq_zero.mp he
    rw [localRatio_eq_neumann, Fin.sum_univ_two, add_halves, show 2 * (t / 2) = t by ring]
    norm_num
    exact_mod_cast hsum
  · rw [show 2 * (t / 2) = t by ring, div_lt_one hn]
    exact besselI_succ_lt 1 hp

/-- For |k| ≤ M the uniform bound uses a plus sign. At d = M = 1 and
k = −1 the difference d − k attains 2, while ||d| − M| is zero. -/
theorem cutoff_distance :
    (∀ d k M : ℤ, |k| ≤ M → (d - k) ^ 2 ≤ (|d| + M) ^ 2) ∧
    ((1 : ℤ) - (-1)) ^ 2 = 4 ∧ (|(1 : ℤ)| - 1) ^ 2 = 0 := by
  refine ⟨fun d k M hk => ?_, by norm_num, by norm_num⟩
  rw [← sq_abs (d - k)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub d k).trans (by gcongr)) _

end LeanHEP.Topics.StrongCP.Audits.R_F001_93
