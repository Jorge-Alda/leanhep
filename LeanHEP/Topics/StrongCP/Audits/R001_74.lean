/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_74

/-!
# R001-74. Regime, cancellation, and transition witnesses

Signed-By: @philip-soerensen-physics | model: mistral-5-flash | effort: max
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_74

open Filter Topology Real Set
open LeanHEP.Topics.StrongCP.AnalyticInsertion
open LeanHEP.Topics.StrongCP.Audits.ANOM_001_10
open LeanHEP.Topics.StrongCP.OddRootOfUnityClassification
open LeanHEP.Topics.StrongCP.Extensions.T001_69
open LeanHEP.Topics.StrongCP.Extensions.T001_74

noncomputable section

/-- The critical slope is a genuine positive root of the phase-`π` rate. -/
theorem lambdaStar_rate_witness :
    0 < lambdaStar ∧ rate (-1) lambdaStar = 0 ∧ 0 < cStar := by
  refine ⟨lambdaStar_pos, ?_, cStar_pos⟩
  simp [rate, Phi_lambdaStar]

/-- At `y=1` and `θ=0`, the absolute and relative thresholds differ:
the absolute rate is positive while the relative rate is negative. -/
theorem absolute_relative_threshold_differ :
    0 < rate 0 1 ∧ rate (cos 0) 1 < 0 ∧
      ¬ Tendsto (fun M : ℕ => Z 0 M (1 * M) - (exp (1 * M * cos 0) : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun M : ℕ => Z 0 M (1 * M) / (exp (1 * M * cos 0) : ℂ)) atTop (𝓝 1) ∧
      Tendsto (fun M : ℕ => rightInsertion coupling 0 1 (M + 1) (1 * M)) atTop (𝓝 (-main 0)) := by
  have hy : (0 : ℝ) < 1 := by norm_num
  have hlog : log (1 + √2) < √2 := by
    have h := Real.log_lt_sub_one_of_pos (show 0 < 1 + √2 by positivity)
      (show 1 + √2 ≠ 1 by
        have hs := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)
        linarith)
    linarith
  have hr0 : 0 < rate 0 1 := by
    unfold rate Phi rho
    norm_num only [one_pow, one_add_one_eq_two]
    rw [one_div, Real.log_inv]
    linarith
  have hr1 : rate (cos 0) 1 < 0 := by
    rw [Real.cos_zero]
    exact rate_one_neg hy
  have hsub := subcritical_and_critical (θ := 0) hy hr1.le
  refine ⟨hr0, hr1, ?_, hsub.2.1, hsub.2.2⟩
  intro h
  exact (not_le.mpr hr0) ((absolute_limit_iff 0 hy).mp h)

/-- The `π/3`, `y=4/3` cancellation has `q=1/2` and positive relative rate. -/
theorem third_cutoff_witness :
    rho (4 / 3) = 1 / 2 ∧ 0 < rate (cos (π / 3)) (4 / 3) ∧
      ∀ n : ℕ, tailCoeff (π / 3) (3 * n) (rho (4 / 3)) = 0 := by
  have hs : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hq : rho (4 / 3) = 1 / 2 := by rw [rho, hs]; norm_num
  exact ⟨hq, third_cutoff.1, third_cutoff.2⟩

/-- Every fixed bound admits the formal zero-denominator-or-large-insertion alternative. -/
theorem third_cutoff_alternative_witness (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, Z (π / 3) (3 * n) (4 / 3 * (3 * n : ℕ)) = 0 ∨
      R < ‖rightInsertion coupling (π / 3) 1 (3 * n + 1) (4 / 3 * (3 * n : ℕ))‖ :=
  third_cutoff_alternative R

/-- The geometric denominator is nonzero at the same root-of-unity parameters. -/
theorem geom_denominator_pi_third :
    1 - phaseExp (π / 3) * (1 / 2 : ℝ) ≠ 0 ∧
      1 / 2 ≤ ‖1 - phaseExp (π / 3) * (1 / 2 : ℝ)‖ := by
  have hnorm := phase_norm (π / 3)
  have hne := geom_ne hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hd := geom_den hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact ⟨hne, by linarith [hd]⟩

/-- The chosen first odd transition point is positive and satisfies the phase-`π` zero equations. -/
theorem transition_odd_one_witness :
    0 < a 1 ∧ H 1 (a 1) = 1 ∧ D 1 (a 1) = 0 ∧ partition coupling π 2 (a 1) 1 = 0 := by
  have h := odd_zero_at_a (M := 1) (by decide : Odd 1)
  exact ⟨a_pos (by norm_num), H_a (by norm_num), h.1, h.2.1⟩

/-- The exact transition prefactor is positive, so its logarithm is meaningful. -/
theorem factorStar_pos_witness : 0 < Transition.factorStar := by
  unfold Transition.factorStar
  have hρ := rho_pos lambdaStar_pos
  have hc := cStar_pos
  positivity

/-- The exact constant/offset limit is available as a compiling audit witness. -/
theorem transition_constant_witness :
    Tendsto (fun M => a M - lambdaStar * M - log M / (2 * cStar)) atTop
      (𝓝 Transition.constantStar) :=
  Transition.transition_constant

/-- The imported strict asymptotic lower bound gives a positive, nontrivial lower bound
for the exact transition constant. -/
theorem constantStar_lower_bound_witness :
    0 < log (3 * √(2 * π) / 4) / cStar ∧
      log (3 * √(2 * π) / 4) / cStar ≤ Transition.constantStar := by
  let C_lo := log (3 * √(2 * π) / 4) / cStar
  have hfactor : 1 < 3 * √(2 * π) / 4 := by
    have h := sqrt_two_pi_gt_two
    linarith
  have hlog : 0 < log (3 * √(2 * π) / 4) := Real.log_pos hfactor
  have hC_lo : 0 < C_lo := div_pos hlog cStar_pos
  have hevent : ∀ᶠ M : ℕ in atTop,
      C_lo ≤ a M - lambdaStar * M - log M / (2 * cStar) := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have h := a_gt_asymptotic hM
    dsimp [C_lo]
    linarith
  have hbound : C_lo ≤ Transition.constantStar :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds (x := C_lo))
      Transition.transition_constant hevent
  exact ⟨hC_lo, hbound⟩

end

end LeanHEP.Topics.StrongCP.Audits.R001_74
