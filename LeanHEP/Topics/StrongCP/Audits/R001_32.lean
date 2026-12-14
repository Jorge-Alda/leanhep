/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LeanHEP.Topics.StrongCP.Extensions.T001_32

/-!
# Blind Adversarial Audit Witness for `R001-32` (Reviewing `T001-32`)

`T001-32` (`track: extension`) formalizes finite Euclidean time-window integration of the
rotor contact correlator in `LeanHEP/Topics/StrongCP/Extensions/T001_32.lean`.
This file certifies `T001-32` by exercising `RotorWindow` across four regimes:

1. **Physical non-vacuity (`r001_32_physical_nonvacuity`):**
   At `m = 1, β = 4, Δφ = 2π` (`Δn = 1`), `full_window` evaluates to `1/4`, and `right_quarter`
   drops the contact term and gives `1 * rotorSmoothTerm 1 4 (2π)`.
2. **Closed-interval endpoint behavior (`r001_32_closed_endpoint_double_counting`):**
   Splitting `[-1, 1]` at the Dirac point `τ' = 0` into `[-1, 0]` and `[0, 1]` double-counts
   `rotorContactSusceptibility m` because `Set.Icc` includes both endpoints.
3. **Zero-length singleton window (`r001_32_singleton_captures_dirac`):**
   `integral m β Δφ 0 0 0 = rotorContactSusceptibility m`.
4. **Load-bearing `hab : a ≤ b` (`r001_32_hab_load_bearing`):**
   For `a = 2 > b = 1`, `Set.Icc 2 1 = ∅` gives `integral 1 4 0 0 2 1 = 0`, whereas the RHS
   formula `(1 - 2) * rotorSmoothTerm 1 4 0` is strictly positive (`1 / (16 π²) ≠ 0`).
-/

namespace LeanHEP.Topics.StrongCP.Audits.R001_32

open LeanHEP.Topics.StrongCP
open LeanHEP.Topics.StrongCP.RotorWindow

noncomputable section

/-- Non-vacuity at `m = 1, β = 4, Δφ = 2π`: `full_window` equals `1/4` and `right_quarter`
equals `rotorSmoothTerm 1 4 (2π)`. -/
theorem r001_32_physical_nonvacuity :
    RotorWindow.integral 1 4 (2 * Real.pi) 0 (-4 / 2) (4 / 2) = 1 / 4 ∧
      RotorWindow.integral 1 4 (2 * Real.pi) 0 (4 / 4) (4 / 2) =
        rotorSmoothTerm 1 4 (2 * Real.pi) := by
  have hfull := full_window 1 4 (2 * Real.pi) (by norm_num) (by norm_num)
  have hq := (right_quarter 1 4 (2 * Real.pi) (by norm_num)).2.2
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_⟩
  · rw [hfull]
    field_simp
    ring
  · rw [hq]
    ring

/-- Closed-interval endpoint behavior: splitting `[-1, 1]` at `τ' = 0` double-counts the
Dirac mass `rotorContactSusceptibility m`. -/
theorem r001_32_closed_endpoint_double_counting (m β Δφ : ℝ) :
    RotorWindow.integral m β Δφ 0 (-1) 0 + RotorWindow.integral m β Δφ 0 0 1 =
      RotorWindow.integral m β Δφ 0 (-1) 1 + rotorContactSusceptibility m := by
  have h1 := integral_eq m β Δφ 0 (-1) 0 (by norm_num)
  have h2 := integral_eq m β Δφ 0 0 1 (by norm_num)
  have h3 := integral_eq m β Δφ 0 (-1) 1 (by norm_num)
  have hm1 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 0 := ⟨by norm_num, le_rfl⟩
  have hm2 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hm3 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [h1, h2, h3, ite_eq_left hm1, ite_eq_left hm2, ite_eq_left hm3]
  ring

/-- Singleton closed window `[0, 0]` captures the full Dirac contact susceptibility. -/
theorem r001_32_singleton_captures_dirac (m β Δφ : ℝ) :
    RotorWindow.integral m β Δφ 0 0 0 = rotorContactSusceptibility m := by
  rw [integral_eq m β Δφ 0 0 0 le_rfl]
  simp

/-- Load-bearing `hab : a ≤ b`: at `a = 2 > b = 1`, `integral 1 4 0 0 2 1 = 0`, while the
RHS formula `(1 - 2) * rotorSmoothTerm 1 4 0` is nonzero. -/
theorem r001_32_hab_load_bearing :
    RotorWindow.integral 1 4 0 0 2 1 = 0 ∧
      (if (0 : ℝ) ∈ Set.Icc (2 : ℝ) 1 then rotorContactSusceptibility 1 else 0) +
        (1 - 2 : ℝ) * rotorSmoothTerm 1 4 0 ≠ 0 := by
  have hempty : Set.Icc (2 : ℝ) 1 = ∅ := Set.Icc_eq_empty (by norm_num)
  refine ⟨?_, ?_⟩
  · unfold RotorWindow.integral
    rw [hempty]
    simp
  · have hnot : (0 : ℝ) ∉ Set.Icc (2 : ℝ) 1 := fun h => by linarith [h.1]
    rw [ite_eq_right hnot, zero_add]
    have hpos : (0 : ℝ) < (1 - 2 : ℝ) * rotorSmoothTerm 1 4 0 := by
      unfold rotorSmoothTerm
      have hsimp : (1 - 2 : ℝ) * (-(1 / (4 * Real.pi ^ 2 * 4 * 1)) + (0 / 4) ^ 2 / (4 * Real.pi ^ 2)) =
          1 / (16 * Real.pi ^ 2) := by ring
      rw [hsimp]
      positivity
    exact ne_of_gt hpos

end

end LeanHEP.Topics.StrongCP.Audits.R001_32
