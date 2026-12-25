import LeanHEP.Topics.StrongCP.Extensions.T001_147

/-!
# A fixed negative order and a change of tail inequality

Review of T001-147, Ai:2020ptm, CPlimits.tex L1999–2026 (EQ-16).
Signed by @arossia94, gpt-6.2-astra, ultra.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_147

open Real Filter Asymptotics AnalyticInsertion Extensions.T001_98 Extensions.T001_147

/-- At fixed order −2 the cubic coefficient in the ratio is positive. -/
theorem ratio_neg_two :
    (fun x : ℝ => besselI (-2) x / besselI 0 x -
      (1 - 2 / x + 1 / x^2 + (1/4) / x^3)) =O[atTop] fun x => (x^4)⁻¹ := by
  refine (besselRatio_expansion (-2) 3).congr_left fun x => ?_
  norm_num [Finset.sum_range_succ, rPoly_zero, rPoly_one_eval, rPoly_two_eval,
    rPoly_three_eval]
  ring

/-- At x = 2 the printed expression strictly bounds the tail at M = 6.
Among natural cutoffs M > 2e, the first cutoff where the reverse strict inequality
holds is larger than six. -/
theorem tail_crossing_at_two :
    besselTail 2 6 < printedBound 2 6 ∧
    ∃ M₀ : ℕ, 6 < M₀ ∧ ∀ M : ℕ, exp 1 * 2 < M →
      (printedBound 2 M < besselTail 2 M ↔ M₀ ≤ M) := by
  have heLo := Real.exp_one_gt_d9
  have heHi := Real.exp_one_lt_d9
  have hadm : exp 1 * 2 < (6 : ℕ) := by push_cast; linarith
  have hsmall : besselTail 2 6 < printedBound 2 6 := by
    apply tail_lt_printedBound_of (by norm_num) hadm
    push_cast
    have ha : 0 ≤ 1 - exp 1 * 2 / 6 := by linarith
    have hb : exp ((2 : ℝ)^2 / (6 + 1)) ≤ exp 1 :=
      Real.exp_le_exp.mpr (by norm_num)
    have hc : 1 ≤ exp (1 / (12 * (6 : ℝ) + 1)) := Real.one_le_exp (by norm_num)
    have hl := mul_le_mul_of_nonneg_left hb ha
    have hr := mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 1 - 2 / (6 + 1))
    have hprod := mul_le_mul_of_nonneg_left (show exp 1 ≤ 3 by linarith) ha
    linarith
  obtain ⟨M₀, _, hcross⟩ := printedBound_threshold (x := 2) (by norm_num) (by linarith)
  exact ⟨hsmall, M₀, lt_of_not_ge (fun h => hsmall.not_gt ((hcross 6 hadm).2 h)), hcross⟩

end LeanHEP.Topics.StrongCP.Audits.R001_147
