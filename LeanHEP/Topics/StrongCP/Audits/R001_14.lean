/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.SubleadingRootOfUnityRatio

/-!
# R001-14 — Exact finite-parameter tests at the cubic root

For the quadratic toy weights the first correction is exact. This lets us
check the shift and its sign before taking a limit. It also exposes the
importance of fixing the cutoff before asserting eventual nonvanishing.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_14

open LeanHEP.Topics.StrongCP.SubleadingRootOfUnity

lemma toy_den (N : ℕ) (x : ℝ) :
    shiftedDen toyBesselModel omega3 N x = phaseSum N + subDen N / (x : ℂ) := by
  unfold shiftedDen toyBesselModel phaseSum subDen
  rw [div_eq_mul_inv _ (x : ℂ), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

lemma toy_num (N : ℕ) (x : ℝ) :
    shiftedNum toyBesselModel omega3 N x = phaseSum N + subNum N / (x : ℂ) := by
  unfold shiftedNum toyBesselModel phaseSum subNum
  rw [div_eq_mul_inv _ (x : ℂ), Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- At every cancelling cutoff and every positive x the toy quotient
already has the exceptional value, with a genuine nonzero denominator. -/
theorem cancelling_cutoff (k : ℕ) (x : ℝ) (hx : 0 < x) :
    shiftedDen toyBesselModel omega3 (3 * k + 1) x ≠ 0 ∧
    shiftedRatio toyBesselModel omega3 (3 * k + 1) x =
      1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) := by
  have hD : shiftedDen toyBesselModel omega3 (3 * k + 1) x ≠ 0 := by
    rw [toy_den, phaseSum_three_mul_add_one, zero_add]
    exact div_ne_zero (subDen_three_mul_add_one_ne_zero k)
      (Complex.ofReal_ne_zero.mpr hx.ne')
  refine ⟨hD, (div_eq_iff hD).mpr ?_⟩
  rw [toy_num, toy_den, phaseSum_three_mul_add_one, subNum_three_mul_add_one,
    subDen_three_mul_add_one, neg_one_sub_four_omega3]
  ring

/-- Delete the two end terms of the cancelling window to recover the
subleading denominator at the preceding cutoff. -/
lemma subDen_multiple_of_three (k : ℕ) :
    subDen (3 * k) = -(9 * (k : ℂ) ^ 2 + 4 * (k : ℂ)) / 2 := by
  have h := subDen_three_mul_add_one k
  unfold subDen at h ⊢
  rw [sum_symWindow_succ, omega3_zpow_neg_three_mul_add_one,
    omega3_zpow_three_mul_add_one, omega3_sq_eq] at h
  push_cast at h
  linear_combination h

/-- Arbitrarily far along the positive x-axis some cutoff still has
zero denominator. The cutoff here varies with x. -/
theorem no_uniform_threshold (X : ℝ) :
    ∃ x : ℝ, X < x ∧ ∃ N : ℕ, shiftedDen toyBesselModel omega3 N x = 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max X 0)
  have hkpos : 0 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
  let x : ℝ := (9 * (k : ℝ) ^ 2 + 4 * k) / 2
  have hx : (k : ℝ) < x := by unfold x; nlinarith [sq_nonneg (k : ℝ)]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hkpos.trans hx).ne'
  refine ⟨x, (lt_of_le_of_lt (le_max_left _ _) hk).trans hx, 3 * k, ?_⟩
  rw [toy_den, phaseSum_three_mul, subDen_multiple_of_three]
  have hcast : -(9 * (k : ℂ) ^ 2 + 4 * (k : ℂ)) / 2 = -(x : ℂ) := by
    unfold x
    push_cast
    ring
  rw [hcast, neg_div, div_self hx0, add_neg_cancel]

end LeanHEP.Topics.StrongCP.Audits.R001_14
