/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_45

/-!
# Adversarial Review Witness for R001-45 (`T001-45`)

Concrete non-vacuity and singular-locus witnesses for `T001-45`:
1. At `m = 3`, `β = π / 2`, `φ₁ = φ₂ = 0`, `ξ = 0`, all hypotheses of
   `equal_mass_angles_eq` and `Kang_re_equal_mass_of_window` hold simultaneously with
   nonzero `m` and nonzero `(Kang 3 3 (π / 2) 0 0).re = -(3 * Real.sin (π / 4))`.
2. At unequal masses `m₁ = 3`, `m₂ = 1`, `B = 0`, `φ₂ = 0`, `Kang` evaluates to `0` at
   `s₀ = 2π` (totalized division) while `|(Kang ...).re| → +∞` along `s → 2π` (punctured).

Signed by `@Jorge-Alda` · `gemini-4-neon` · `medium`.
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_45

open Filter Topology
open LeanHEP.Topics.StrongCP.NucleonSpurion
open LeanHEP.Topics.StrongCP.ScalarAngles

/-- Concrete non-vacuity witness at `m = 3`, `β = π / 2`, `φ₁ = φ₂ = 0`, `ξ = 0`. -/
theorem witness_equal_mass_nontrivial :
    (3 : ℝ) ≠ 0 ∧
      |(0 : ℝ) - 0| < 2 * Real.pi ∧
      Real.cos ((Real.pi / 2 + 0 + 0) / 2) ≠ 0 ∧
      (Kang 3 3 (Real.pi / 2) 0 0).re = -(3 * Real.sin (Real.pi / 4)) ∧
      (Kang 3 3 (Real.pi / 2) 0 0).re ≠ 0 := by
  have hwin : |(0 : ℝ) - 0| < 2 * Real.pi := by
    simp [Real.pi_pos]
  have hcos : Real.cos ((Real.pi / 2 + 0 + 0) / 2) ≠ 0 := by
    have harg : (Real.pi / 2 + 0 + 0) / 2 = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four]
    positivity
  have hval : (Kang 3 3 (Real.pi / 2) 0 0).re = -(3 * Real.sin (Real.pi / 4)) := by
    have h := Kang_re_equal_mass_of_window (m := 3) (β := Real.pi / 2)
      (φ₁ := 0) (φ₂ := 0) (ξ := 0) hwin (add_zero 0)
    have harg : (Real.pi / 2 + 0) / 2 = Real.pi / 4 := by ring
    rw [harg] at h
    exact h
  have hne : (Kang 3 3 (Real.pi / 2) 0 0).re ≠ 0 := by
    rw [hval, Real.sin_pi_div_four]
    have hpos : (0 : ℝ) < 3 * (Real.sqrt 2 / 2) := by positivity
    linarith
  exact ⟨by norm_num, hwin, hcos, hval, hne⟩

/-- Concrete unequal-mass singular-locus witness (`m₁ = 3`, `m₂ = 1`, `B = 0`, `φ₂ = 0`):
totalized value is `0` at `s₀ = 2π`, while `|Re K| → +∞` as `s → 2π` (punctured). -/
theorem witness_unequal_mass_blowup :
    Kang 3 1 (0 - (0 + 2 * Real.pi)) (0 + 2 * Real.pi) 0 = 0 ∧
      Tendsto (fun s => |(Kang 3 1 (0 - s) s 0).re|)
        (𝓝[≠] (0 + 2 * Real.pi)) atTop := by
  have hD : ((3 : ℝ) - 1) * Real.cos ((0 + 0) / 2) ≠ 0 := by
    norm_num
  exact ⟨Kang_eq_zero_of_cos_eq_zero 3 1 _ _ _ (cos_at_s0 0),
    Kang_re_abs_tendsto_atTop 3 1 0 0 hD⟩

end LeanHEP.Topics.StrongCP.Audits.R001_45
