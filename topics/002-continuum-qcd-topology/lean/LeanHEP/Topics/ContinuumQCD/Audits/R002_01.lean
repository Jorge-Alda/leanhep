import LeanHEP.Topics.ContinuumQCD.Extensions.T002_01

/-!
# Shared thresholds for two predicates on the same interval

Independent review of T002-01 by @arossia94 (gpt-6.2-astra, ultra).
The examples use the predicates defined in the reviewed module.
-/

namespace LeanHEP.Topics.ContinuumQCD.Audits.R002_01

open Filter Extensions.T002_01

/-- For the product inequality, a common tail exists precisely when the
tolerances admit a strictly positive lower bound. This includes the empty set. -/
theorem halfLine_shared_iff_positive_lower_bound (E : Set ℝ) :
    (∀ᶠ β in atTop, ∀ ε ∈ E, counterexampleHalfLine β ε) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ E, δ ≤ ε := by
  rw [Filter.eventually_atTop]
  constructor
  · rintro ⟨t, ht⟩
    let b := max t 1
    have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
    refine ⟨1 / b, div_pos zero_lt_one hb, fun ε hε => ?_⟩
    exact (div_le_iff₀ hb).2 (by simpa [mul_comm] using (ht b (le_max_left t 1) ε hε).2)
  · rintro ⟨δ, hδ, hE⟩
    refine ⟨1 / δ, fun β hβ ε hε => ?_⟩
    have hpos : 0 < β := lt_of_lt_of_le (div_pos zero_lt_one hδ) hβ
    exact ⟨hpos, ((div_le_iff₀ hδ).1 hβ).trans
      (mul_le_mul_of_nonneg_left (hE ε hε) hpos.le)⟩

/-- On the same closed interval the product predicate admits a shared tail
and the shifted predicate fails to admit one. -/
theorem shared_threshold_on_Icc_depends_on_predicate :
    (∀ᶠ β in atTop, ∀ ε ∈ Set.Icc (1 : ℝ) 2, counterexampleHalfLine β ε) ∧
    ¬ (∀ᶠ β in atTop, ∀ ε ∈ Set.Icc (1 : ℝ) 2, counterexampleCompact β ε) := by
  exact ⟨(halfLine_shared_iff_positive_lower_bound _).2
    ⟨1, zero_lt_one, fun _ hε => hε.1⟩, counterexampleCompact_not_shared_Icc⟩

/-- The positivity field in the pinned pointwise statement excludes the
entire nonpositive coupling range, at every real tolerance. -/
theorem theoryAt_impossible_of_nonpos {β ε : ℝ} (hβ : β ≤ 0) :
    ¬ YM.Massive.TheoryAt β ε := by
  intro h
  obtain ⟨w⟩ := (theoryAt_iff_nonempty_witness β ε).mp h
  exact (not_lt_of_ge hβ) w.beta_pos

end LeanHEP.Topics.ContinuumQCD.Audits.R002_01
