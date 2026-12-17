/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_69

/-!
# Review of the transition region in T001-69

We use the same phase, mass, coupling and strict cutoff throughout. For even
radii we compare two sequences of positive volumes with the same limiting
value of x/M. For odd radii we locate the zeros relative to the critical ray.

Signed-By: @arossia94 | model: gpt-6.3-astra | effort: unknown
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_69

open Filter Topology Real
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.Extensions.T001_69

noncomputable section

/-- At zero volume the partition sum equals one. The extra volume factor
in the denominator of the insertion nevertheless vanishes. This explains
the hypothesis `0 < x` in `rightInsertion_eq_one_sub`. -/
theorem zero_volume (M : ℕ) (hM : 1 ≤ M) :
    partition coupling π (M + 1) 0 1 = 1 ∧
    rightInsertion coupling π 1 (M + 1) 0 = 0 ∧
    1 - (-1 : ℝ) ^ M * (h M 0 / G M 0) = 1 := by
  simp [partition_pi, D_at_zero, rightInsertion, h_zero hM]

/-- At the centre of the odd transition, the partition sum vanishes at
positive volume. Substituting u = 0 in the limiting expression would give
a different totalized value. Neither value represents an ordinary ratio. -/
theorem odd_centre {M : ℕ} (hM : Odd M) :
    0 < a M ∧ partition coupling π (M + 1) (a M) 1 = 0 ∧
    rightInsertion coupling π 1 (M + 1) (a M) = 0 ∧
    1 + cStar * exp (cStar * 0) / (1 - exp (cStar * 0)) = 1 := by
  have hpos : 1 ≤ M := by obtain ⟨k, rfl⟩ := hM; omega
  have hz := (odd_zero_at_a hM).2.1
  exact ⟨a_pos hpos, hz, by simp [rightInsertion, hz], by simp⟩

/-- An arbitrarily small interval of slopes above the critical one contains
a zero at arbitrarily large odd radius. Hence the threshold in the
supercritical estimate cannot be chosen independently of the slope. -/
theorem zeros_above_critical {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ M : ℕ, K < M ∧ Odd M ∧ ∃ t : ℝ, lambdaStar < t ∧ t < lambdaStar + ε ∧
      partition coupling π (M + 1) (t * M) 1 = 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (a_div_M_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right lambdaStar hε)))
  let M := 2 * (K + m) + 1
  have hM : Odd M := ⟨K + m, rfl⟩
  have hpos : 1 ≤ M := by unfold M; omega
  have hp : (0 : ℝ) < M := Nat.cast_pos.mpr hpos
  refine ⟨M, by unfold M; omega, hM, a M / M,
    (lt_div_iff₀ hp).2 (lambdaStar_mul_lt_a hpos), hm M (by unfold M; omega), ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  exact (odd_zero_at_a hM).2.1

/-- At even radius both volumes give genuine ratios. -/
theorem even_denominators (k : ℕ) :
    let M := 2 * k + 2
    0 < lambdaStar * M ∧ 0 < a M ∧
    partition coupling π (M + 1) (lambdaStar * M) 1 ≠ 0 ∧
    partition coupling π (M + 1) (a M) 1 ≠ 0 := by
  dsimp only
  have hp : 1 ≤ 2 * k + 2 := by omega
  have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  exact ⟨mul_pos lambdaStar_pos (Nat.cast_pos.mpr hp), a_pos hp,
    (rightInsertion_ray_le_critical lambdaStar_pos le_rfl).1 _ hp,
    (even_ne_zero hev (a_pos hp)).2⟩

/-- The limiting slope alone does not determine the answer, even if we
restrict both sequences to the same even radii. The critical ray gives
one, whereas the centres of the transitions give a negative limit. -/
theorem same_slope_distinct_limits :
    Tendsto (fun k : ℕ => a (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ)) atTop (𝓝 lambdaStar) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling π 1 (2 * k + 3)
      (lambdaStar * ((2 * k + 2 : ℕ) : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun k : ℕ => rightInsertion coupling π 1 (2 * k + 3)
      (a (2 * k + 2))) atTop (𝓝 ((1 - cStar / 2 : ℝ) : ℂ)) ∧
    1 - cStar / 2 < 0 := by
  have he : Tendsto (fun k : ℕ => 2 * k + 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  refine ⟨a_div_M_tendsto.comp he,
    (rightInsertion_ray_le_critical lambdaStar_pos le_rfl).2.comp he, ?_, ?_⟩
  · simpa only [add_zero, mul_zero, Real.exp_zero, mul_one, one_add_one_eq_two] using
      (rightInsertion_transition_even 0).2
  · linarith [cStar_gt_two]

end

end LeanHEP.Topics.StrongCP.Audits.R001_69
