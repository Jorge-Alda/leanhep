import LeanHEP.Topics.StrongCP.Extensions.T001_131

/-!
# Endpoint tests and a growing displacement

Ai:2025quf, clearingcomment.tex L146–164. The window [0,1] contains only the left
endpoint of [0,2]. The same smooth term enters both cutoff limits.
-/

open Filter MeasureTheory Topology Real LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.Extensions.T001_120
open LeanHEP.Topics.StrongCP.Extensions.T001_131

noncomputable section
namespace LeanHEP.Topics.StrongCP.Audits.R001_131

/-- At the left insertion on a proper left window the two tested weights agree
exactly when the test vanishes there. For example, take the identity function. -/
theorem left_contact {β b : ℝ} (_hb : 0 < b) (hlt : b < β) (f : ℝ → ℝ) :
    fixedWeight β 0 0 b * f 0 = periodicTerm β 0 0 b f ↔ f 0 = 0 := by
  simp only [fixedWeight, periodicTerm, ite_true, true_or, ite_eq_right hlt.ne, add_zero, one_mul]
  constructor <;> intro h <;> linarith

/-- With m = 1, β = d = 2 and f(t) = 1 + t the smooth term contributes 3/(16π²).
The fixed and periodic contact contributions are 1/(4π²) and 1/(8π²). -/
theorem left_limits :
    Tendsto (fun N => ∫ t in (0:ℝ)..1, fixedCorrelator 1 2 2 N t 0 * (1 + t))
      atTop (𝓝 (7 / (16 * π ^ 2))) ∧
    Tendsto (fun N => ∫ t in (0:ℝ)..1, modeVelocity 1 2 2 N t 0 * (1 + t))
      atTop (𝓝 (5 / (16 * π ^ 2))) := by
  have hf : ContDiff ℝ 1 (fun t : ℝ => 1 + t) := by fun_prop
  have hi : (∫ t in (0:ℝ)..1, 1 + t) = 3 / 2 := by
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun t => t)
      intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    norm_num
  have hu : (0 : ℝ) ∈ Set.Icc 0 2 := ⟨le_rfl, by norm_num⟩
  have h₁ := fixed_pairing (m := 1) (a := 0) (b := 1) one_pos (by norm_num) 2 hu
    le_rfl one_pos (by norm_num) hf
  have h₂ := periodic_pairing (m := 1) (a := 0) (b := 1) one_pos (by norm_num) 2 hu
    le_rfl one_pos (by norm_num) hf
  rw [hi] at h₁ h₂
  constructor
  · convert h₁ using 2
    norm_num [rotorContactSusceptibility, fixedWeight, rotorSmoothTerm]
    field_simp
    ring
  · convert h₂ using 2
    norm_num [rotorContactSusceptibility, periodicTerm, rotorSmoothTerm]
    field_simp
    ring

/-- Both cutoff and period grow. With N = n+1 and β = d = N² the contact share
tends to zero, but the displacement term survives on [−1,1]. -/
theorem growing_displacement :
    Tendsto (fun n : ℕ => ∫ t in (-1:ℝ)..1,
      modeVelocity 1 ((n + 1 : ℝ) ^ 2) ((n + 1 : ℝ) ^ 2) (n + 1) t 0)
      atTop (𝓝 (1 / (2 * π ^ 2))) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n := 2) (by decide)).comp ht))
  have hr : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (1 / (n + 1 : ℝ) ^ 2))
      atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp ht).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    have hn : (0 : ℝ) < n + 1 := by positivity
    field_simp
  have hd : Tendsto (fun n : ℕ => ((n + 1 : ℝ) ^ 2) ^ 2 * 1 / ((n + 1 : ℝ) ^ 2) ^ 2)
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [mul_one, div_self (by positivity)]
  simpa only [zero_sub, zero_add, share_zero, mul_zero] using
    (window_joint (ι := ℕ) (m := 1) (u := 0) (N := fun n : ℕ => n + 1)
      (β := fun n : ℕ => (n + 1 : ℝ) ^ 2) (d := fun n : ℕ => (n + 1 : ℝ) ^ 2) (L := fun _ => 1)
      one_pos (by intro i; positivity) (fun _ => zero_le_one) hy hr hd)

end LeanHEP.Topics.StrongCP.Audits.R001_131
